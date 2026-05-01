import sys
import time
from logic import parse, Sequent
import prover
import improved_prover

def run_prover(formula_text, mode='improved'):
    try:
        f = parse(formula_text)
        if mode == 'baseline':
            p = prover.Prover(f)
            res = p.prove(Sequent([], [f]))
        else:
            p = improved_prover.ImprovedProver()
            res = p.prove(Sequent([], [f]), {}) is not None
        return res
    except Exception as e:
        return f"Error: {e}"

def main():
    if len(sys.argv) < 2:
        print("Usage: python3 main.py <formula_file> [--baseline]")
        return

    filename = sys.argv[1]
    mode = 'baseline' if '--baseline' in sys.argv else 'improved'

    with open(filename, 'r') as f:
        lines = [line.strip() for line in f if line.strip()]

    print(f"Running in {mode} mode on {len(lines)} formulas...")
    print("-" * 60)
    
    total_start = time.time()
    for line in lines:
        start = time.time()
        res = run_prover(line, mode)
        end = time.time()
        status = "PROVED" if res is True else ("NOT PROVED" if res is False else res)
        print(f"Formula: {line}")
        print(f"Result:  {status} ({(end-start)*1000:.2f}ms)")
        print("-" * 60)
    
    total_end = time.time()
    print(f"Total time: {total_end - total_start:.4f}s")

if __name__ == "__main__":
    main()
