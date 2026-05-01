from logic import *
import copy

def get_all_terms(formulas):
    terms = set()
    def collect(f):
        if isinstance(f, Atom):
            for arg in f.args:
                collect_term(arg)
        elif isinstance(f, Not): collect(f.formula)
        elif isinstance(f, (And, Or, Implies)):
            collect(f.left)
            collect(f.right)
        elif isinstance(f, (Forall, Exists)):
            collect(f.formula)
    def collect_term(t):
        if isinstance(t, Function):
            terms.add(t)
            for arg in t.args: collect_term(arg)
        elif isinstance(t, Variable):
            pass
    for f in formulas: collect(f)
    return terms

class Prover:
    def __init__(self, formula):
        self.root_formula = formula
        self.fresh_count = 0
        self.instantiated = {}
        self.nodes_explored = 0

    def get_fresh_constant(self):
        self.fresh_count += 1
        return Function(f"c{self.fresh_count}", [])

    def prove(self, sequent, depth=0, max_depth=20):
        self.nodes_explored += 1
        if depth > max_depth: return False

        if any(f in sequent.suc for f in sequent.ant): return True
        if any(isinstance(f, Top) for f in sequent.suc): return True
        if any(isinstance(f, Bottom) for f in sequent.ant): return True

        for f in list(sequent.ant):
            if isinstance(f, Not):
                return self.prove(Sequent(sequent.ant - {f}, sequent.suc | {f.formula}), depth + 1)
        for f in list(sequent.suc):
            if isinstance(f, Not):
                return self.prove(Sequent(sequent.ant | {f.formula}, sequent.suc - {f}), depth + 1)

        for f in list(sequent.ant):
            if isinstance(f, And):
                return self.prove(Sequent(sequent.ant - {f} | {f.left, f.right}, sequent.suc), depth + 1)
        for f in list(sequent.suc):
            if isinstance(f, Or):
                return self.prove(Sequent(sequent.ant, sequent.suc - {f} | {f.left, f.right}), depth + 1)
            if isinstance(f, Implies):
                return self.prove(Sequent(sequent.ant | {f.left}, sequent.suc - {f} | {f.right}), depth + 1)

        for f in list(sequent.suc):
            if isinstance(f, And):
                return self.prove(Sequent(sequent.ant, sequent.suc - {f} | {f.left}), depth + 1) and \
                       self.prove(Sequent(sequent.ant, sequent.suc - {f} | {f.right}), depth + 1)
        for f in list(sequent.ant):
            if isinstance(f, Or):
                return self.prove(Sequent(sequent.ant - {f} | {f.left}, sequent.suc), depth + 1) and \
                       self.prove(Sequent(sequent.ant - {f} | {f.right}, sequent.suc), depth + 1)
            if isinstance(f, Implies):
                return self.prove(Sequent(sequent.ant - {f}, sequent.suc | {f.left}), depth + 1) and \
                       self.prove(Sequent(sequent.ant - {f} | {f.right}, sequent.suc), depth + 1)

        for f in list(sequent.suc):
            if isinstance(f, Forall):
                c = self.get_fresh_constant()
                return self.prove(Sequent(sequent.ant, sequent.suc - {f} | {f.formula.substitute(f.var, c)}), depth + 1)
        for f in list(sequent.ant):
            if isinstance(f, Exists):
                c = self.get_fresh_constant()
                return self.prove(Sequent(sequent.ant - {f} | {f.formula.substitute(f.var, c)}, sequent.suc), depth + 1)

        all_terms = get_all_terms(list(sequent.ant) + list(sequent.suc))
        if not all_terms: all_terms.add(self.get_fresh_constant())

        for f in list(sequent.ant):
            if isinstance(f, Forall):
                used = self.instantiated.get((f, sequent), set())
                for t in all_terms:
                    if t not in used:
                        new_used = set(used); new_used.add(t)
                        self.instantiated[(f, sequent)] = new_used
                        return self.prove(Sequent(sequent.ant | {f.formula.substitute(f.var, t)}, sequent.suc), depth + 1)
        
        for f in list(sequent.suc):
            if isinstance(f, Exists):
                used = self.instantiated.get((f, sequent), set())
                for t in all_terms:
                    if t not in used:
                        new_used = set(used); new_used.add(t)
                        self.instantiated[(f, sequent)] = new_used
                        return self.prove(Sequent(sequent.ant, sequent.suc | {f.formula.substitute(f.var, t)}), depth + 1)

        for f in list(sequent.ant):
            if isinstance(f, Forall):
                t = self.get_fresh_constant()
                return self.prove(Sequent(sequent.ant | {f.formula.substitute(f.var, t)}, sequent.suc), depth + 1)
        for f in list(sequent.suc):
            if isinstance(f, Exists):
                t = self.get_fresh_constant()
                return self.prove(Sequent(sequent.ant, sequent.suc | {f.formula.substitute(f.var, t)}), depth + 1)

        return False

def solve(formula_text):
    f = parse(formula_text)
    p = Prover(f)
    res = p.prove(Sequent([], [f]))
    return res, p.nodes_explored

if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1:
        with open(sys.argv[1], 'r') as f:
            for line in f:
                line = line.strip()
                if not line: continue
                print(f"Formula: {line}")
                res, steps = solve(line)
                print(f"Result: {'PROVED' if res else 'NOT PROVED'} (Steps: {steps})")
