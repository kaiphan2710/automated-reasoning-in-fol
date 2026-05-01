from logic import *
import copy

def apply_subst_term(t, subst):
    if isinstance(t, Variable) and t.name in subst:
        return apply_subst_term(subst[t.name], subst)
    if isinstance(t, Function):
        new_f = Function(t.name, [apply_subst_term(a, subst) for a in t.args])
        if hasattr(t, 'level'):
            new_f.level = t.level
        return new_f
    return t

def unify_terms(t1, t2, subst, meta_levels, current_level):
    t1 = apply_subst_term(t1, subst)
    t2 = apply_subst_term(t2, subst)
    if t1 == t2: return subst
    if isinstance(t1, Variable) and t1.name.startswith('?'):
        if occurs_check(t1, t2): return None
        if not check_level(t2, meta_levels[t1.name], meta_levels): return None
        subst[t1.name] = t2
        return subst
    if isinstance(t2, Variable) and t2.name.startswith('?'):
        if occurs_check(t2, t1): return None
        if not check_level(t1, meta_levels[t2.name], meta_levels): return None
        subst[t2.name] = t1
        return subst
    if isinstance(t1, Function) and isinstance(t2, Function):
        if t1.name != t2.name or len(t1.args) != len(t2.args): return None
        for a1, a2 in zip(t1.args, t2.args):
            subst = unify_terms(a1, a2, subst, meta_levels, current_level)
            if subst is None: return None
        return subst
    return None

def check_level(t, max_level, meta_levels):
    if isinstance(t, Variable):
        if t.name.startswith('?'):
            return meta_levels[t.name] <= max_level
        return True
    if isinstance(t, Function):
        lvl = getattr(t, 'level', 0)
        if lvl > max_level:
            return False
        return all(check_level(a, max_level, meta_levels) for a in t.args)
    return True

def occurs_check(v, t):
    if v == t: return True
    if isinstance(t, Function):
        return any(occurs_check(v, a) for a in t.args)
    return False

def unify_formulas(f1, f2, subst, meta_levels, current_level):
    if isinstance(f1, Atom) and isinstance(f2, Atom):
        if f1.name != f2.name or len(f1.args) != len(f2.args): return None
        for a1, a2 in zip(f1.args, f2.args):
            subst = unify_terms(a1, a2, subst, meta_levels, current_level)
            if subst is None: return None
        return subst
    return None

class ImprovedProver:
    def __init__(self):
        self.fresh_count = 0
        self.meta_count = 0
        self.current_level = 0
        self.meta_levels = {}
        self.instantiation_limit = 2
        self.nodes_explored = 0

    def get_fresh_constant(self):
        self.fresh_count += 1
        c = Function(f"c{self.fresh_count}", [])
        c.level = self.current_level
        return c

    def get_fresh_meta(self):
        self.meta_count += 1
        name = f"?X{self.meta_count}"
        self.meta_levels[name] = self.current_level
        return Variable(name)

    def prove(self, sequent, subst, depth=0, max_depth=40, inst_counts={}):
        self.nodes_explored += 1
        if depth > max_depth: return None

        # 1. Try to close branch
        for fa in sequent.ant:
            for fs in sequent.suc:
                s = unify_formulas(fa, fs, copy.deepcopy(subst), self.meta_levels, self.current_level)
                if s is not None: return s
        if any(isinstance(f, Top) for f in sequent.suc): return subst
        if any(isinstance(f, Bottom) for f in sequent.ant): return subst

        # 2. Non-branching rules
        for f in list(sequent.ant):
            if isinstance(f, Not):
                return self.prove(Sequent(sequent.ant - {f}, sequent.suc | {f.formula}), subst, depth + 1, max_depth, inst_counts)
            if isinstance(f, And):
                return self.prove(Sequent(sequent.ant - {f} | {f.left, f.right}, sequent.suc), subst, depth + 1, max_depth, inst_counts)
        for f in list(sequent.suc):
            if isinstance(f, Not):
                return self.prove(Sequent(sequent.ant | {f.formula}, sequent.suc - {f}), subst, depth + 1, max_depth, inst_counts)
            if isinstance(f, Or):
                return self.prove(Sequent(sequent.ant, sequent.suc - {f} | {f.left, f.right}), subst, depth + 1, max_depth, inst_counts)
            if isinstance(f, Implies):
                return self.prove(Sequent(sequent.ant | {f.left}, sequent.suc - {f} | {f.right}), subst, depth + 1, max_depth, inst_counts)

        # 3. Fresh constants
        for f in list(sequent.suc):
            if isinstance(f, Forall):
                old_level = self.current_level
                self.current_level += 1
                c = self.get_fresh_constant()
                res = self.prove(Sequent(sequent.ant, sequent.suc - {f} | {f.formula.substitute(f.var, c)}), subst, depth + 1, max_depth, inst_counts)
                self.current_level = old_level
                return res
        for f in list(sequent.ant):
            if isinstance(f, Exists):
                old_level = self.current_level
                self.current_level += 1
                c = self.get_fresh_constant()
                res = self.prove(Sequent(sequent.ant - {f} | {f.formula.substitute(f.var, c)}, sequent.suc), subst, depth + 1, max_depth, inst_counts)
                self.current_level = old_level
                return res

        # 4. Branching rules
        for f in list(sequent.suc):
            if isinstance(f, And):
                new_suc = sequent.suc - {f}
                s = self.prove(Sequent(sequent.ant, new_suc | {f.left}), subst, depth + 1, max_depth, inst_counts)
                if s is not None:
                    return self.prove(Sequent(sequent.ant, new_suc | {f.right}), s, depth + 1, max_depth, inst_counts)
                return None
        for f in list(sequent.ant):
            if isinstance(f, Or):
                new_ant = sequent.ant - {f}
                s = self.prove(Sequent(new_ant | {f.left}, sequent.suc), subst, depth + 1, max_depth, inst_counts)
                if s is not None:
                    return self.prove(Sequent(new_ant | {f.right}, sequent.suc), s, depth + 1, max_depth, inst_counts)
                return None
            if isinstance(f, Implies):
                new_ant = sequent.ant - {f}
                s = self.prove(Sequent(new_ant, sequent.suc | {f.left}), subst, depth + 1, max_depth, inst_counts)
                if s is not None:
                    return self.prove(Sequent(new_ant | {f.right}, sequent.suc), s, depth + 1, max_depth, inst_counts)
                return None

        # 5. Meta-variables
        for f in list(sequent.ant):
            if isinstance(f, Forall):
                count = inst_counts.get(f, 0)
                if count < self.instantiation_limit:
                    new_inst_counts = inst_counts.copy()
                    new_inst_counts[f] = count + 1
                    X = self.get_fresh_meta()
                    new_ant = (sequent.ant - {f}) | {f.formula.substitute(f.var, X), f}
                    return self.prove(Sequent(new_ant, sequent.suc), subst, depth + 1, max_depth, new_inst_counts)
        for f in list(sequent.suc):
            if isinstance(f, Exists):
                count = inst_counts.get(f, 0)
                if count < self.instantiation_limit:
                    new_inst_counts = inst_counts.copy()
                    new_inst_counts[f] = count + 1
                    X = self.get_fresh_meta()
                    new_suc = (sequent.suc - {f}) | {f.formula.substitute(f.var, X), f}
                    return self.prove(Sequent(sequent.ant, new_suc), subst, depth + 1, max_depth, new_inst_counts)

        return None

def solve_improved(formula_text):
    f = parse(formula_text)
    p = ImprovedProver()
    res = p.prove(Sequent([], [f]), {})
    return res is not None, p.nodes_explored

if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1:
        with open(sys.argv[1], 'r') as f:
            for line in f:
                line = line.strip()
                if not line: continue
                print(f"Formula: {line}")
                res, steps = solve_improved(line)
                print(f"Result: {'PROVED' if res else 'NOT PROVED'} (Steps: {steps})")
