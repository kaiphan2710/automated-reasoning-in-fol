import re

class Term:
    def substitute(self, var, term):
        raise NotImplementedError

class Variable(Term):
    def __init__(self, name):
        self.name = name
    def __repr__(self):
        return self.name
    def __eq__(self, other):
        return isinstance(other, Variable) and self.name == other.name
    def __hash__(self):
        return hash(self.name)
    def substitute(self, var, term):
        if self == var:
            return term
        return self

class Function(Term):
    def __init__(self, name, args=[]):
        self.name = name
        self.args = args
        self.level = getattr(self, 'level', 0)
    def __repr__(self):
        if not self.args:
            return self.name
        return f"{self.name}({', '.join(map(str, self.args))})"
    def __eq__(self, other):
        return isinstance(other, Function) and self.name == other.name and self.args == other.args
    def __hash__(self):
        return hash((self.name, tuple(self.args)))
    def substitute(self, var, term):
        new_f = Function(self.name, [a.substitute(var, term) for a in self.args])
        if hasattr(self, 'level'):
            new_f.level = self.level
        return new_f

class Formula:
    def substitute(self, var, term):
        raise NotImplementedError

class Atom(Formula):
    def __init__(self, name, args=[]):
        self.name = name
        self.args = args
    def __repr__(self):
        if not self.args:
            return self.name
        return f"{self.name}({', '.join(map(str, self.args))})"
    def __eq__(self, other):
        return isinstance(other, Atom) and self.name == other.name and self.args == other.args
    def __hash__(self):
        return hash((self.name, tuple(self.args)))
    def substitute(self, var, term):
        return Atom(self.name, [a.substitute(var, term) for a in self.args])

class Top(Formula):
    def __repr__(self):
        return "T"
    def __eq__(self, other):
        return isinstance(other, Top)
    def __hash__(self):
        return hash("Top")
    def substitute(self, var, term):
        return self

class Bottom(Formula):
    def __repr__(self):
        return "F"
    def __eq__(self, other):
        return isinstance(other, Bottom)
    def __hash__(self):
        return hash("Bottom")
    def substitute(self, var, term):
        return self

class Not(Formula):
    def __init__(self, f):
        self.formula = f
    def __repr__(self):
        return f"~{self.formula}"
    def __eq__(self, other):
        return isinstance(other, Not) and self.formula == other.formula
    def __hash__(self):
        return hash(("Not", self.formula))
    def substitute(self, var, term):
        return Not(self.formula.substitute(var, term))

class And(Formula):
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __repr__(self):
        return f"({self.left} & {self.right})"
    def __eq__(self, other):
        return isinstance(other, And) and self.left == other.left and self.right == other.right
    def __hash__(self):
        return hash(("And", self.left, self.right))
    def substitute(self, var, term):
        return And(self.left.substitute(var, term), self.right.substitute(var, term))

class Or(Formula):
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __repr__(self):
        return f"({self.left} | {self.right})"
    def __eq__(self, other):
        return isinstance(other, Or) and self.left == other.left and self.right == other.right
    def __hash__(self):
        return hash(("Or", self.left, self.right))
    def substitute(self, var, term):
        return Or(self.left.substitute(var, term), self.right.substitute(var, term))

class Implies(Formula):
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __repr__(self):
        return f"({self.left} -> {self.right})"
    def __eq__(self, other):
        return isinstance(other, Implies) and self.left == other.left and self.right == other.right
    def __hash__(self):
        return hash(("Implies", self.left, self.right))
    def substitute(self, var, term):
        return Implies(self.left.substitute(var, term), self.right.substitute(var, term))

class Forall(Formula):
    def __init__(self, var, f):
        self.var = var
        self.formula = f
    def __repr__(self):
        return f"forall {self.var}. {self.formula}"
    def __eq__(self, other):
        return isinstance(other, Forall) and self.var == other.var and self.formula == other.formula
    def __hash__(self):
        return hash(("Forall", self.var, self.formula))
    def substitute(self, var, term):
        if self.var == var:
            return self
        return Forall(self.var, self.formula.substitute(var, term))

class Exists(Formula):
    def __init__(self, var, f):
        self.var = var
        self.formula = f
    def __repr__(self):
        return f"exists {self.var}. {self.formula}"
    def __eq__(self, other):
        return isinstance(other, Exists) and self.var == other.var and self.formula == other.formula
    def __hash__(self):
        return hash(("Exists", self.var, self.formula))
    def substitute(self, var, term):
        if self.var == var:
            return self
        return Exists(self.var, self.formula.substitute(var, term))

class Sequent:
    def __init__(self, ant, suc):
        self.ant = set(ant)
        self.suc = set(suc)
    def __repr__(self):
        return f"{', '.join(map(str, self.ant))} |- {', '.join(map(str, self.suc))}"
    def __eq__(self, other):
        return self.ant == other.ant and self.suc == other.suc
    def __hash__(self):
        return hash((frozenset(self.ant), frozenset(self.suc)))

class Parser:
    def __init__(self, text):
        self.tokens = re.findall(r'[a-z][a-z0-9]*|[A-Z][A-Za-z0-9]*|forall|exists|[&|~()]|->|\.|,', text)
        self.pos = 0

    def peek(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def consume(self, expected=None):
        token = self.peek()
        if expected and token != expected:
            raise Exception(f"Expected {expected}, got {token}")
        self.pos += 1
        return token

    def parse_term(self):
        name = self.consume()
        if self.peek() == '(':
            self.consume('(')
            args = []
            while self.peek() != ')':
                args.append(self.parse_term())
                if self.peek() == ',':
                    self.consume(',')
            self.consume(')')
            return Function(name, args)
        if name[0].islower() and name not in ['forall', 'exists']:
            if name[0] in 'xyzuVw':
                return Variable(name)
            return Function(name, [])
        return Variable(name)

    def parse_primary(self):
        token = self.peek()
        if token == 'forall':
            self.consume('forall')
            var = Variable(self.consume())
            self.consume('.')
            return Forall(var, self.parse_primary())
        if token == 'exists':
            self.consume('exists')
            var = Variable(self.consume())
            self.consume('.')
            return Exists(var, self.parse_primary())
        if token == '~':
            self.consume('~')
            return Not(self.parse_primary())
        if token == '(':
            self.consume('(')
            f = self.parse_implies()
            self.consume(')')
            return f
        if token == 'T': self.consume(); return Top()
        if token == 'F': self.consume(); return Bottom()
        name = self.consume()
        if self.peek() == '(':
            self.consume('(')
            args = []
            while self.peek() != ')':
                args.append(self.parse_term())
                if self.peek() == ',':
                    self.consume(',')
            self.consume(')')
            return Atom(name, args)
        return Atom(name, [])

    def parse_and(self):
        left = self.parse_primary()
        while self.peek() == '&':
            self.consume('&')
            right = self.parse_primary()
            left = And(left, right)
        return left

    def parse_or(self):
        left = self.parse_and()
        while self.peek() == '|':
            self.consume('|')
            right = self.parse_and()
            left = Or(left, right)
        return left

    def parse_implies(self):
        left = self.parse_or()
        if self.peek() == '->':
            self.consume('->')
            right = self.parse_implies()
            return Implies(left, right)
        return left

def parse(text):
    return Parser(text).parse_implies()
