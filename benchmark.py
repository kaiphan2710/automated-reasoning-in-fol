import time
import os
import prover
import improved_prover
from logic import parse

def load_dataset(filepath):
    if not os.path.exists(filepath):
        return []
    with open(filepath, 'r') as f:
        return [line.strip() for line in f if line.strip()]

datasets = {
    "Propositional": "testcase/dataset_prop.txt",
    "FOL Easy": "testcase/dataset_fol_easy.txt",
    "FOL Hard": "testcase/dataset_fol_hard.txt",
    "Invalid/Non-Tautologies": "testcase/dataset_invalid.txt"
}

def run_benchmark():
    header = f"{'Dataset / Formula':<50} | {'Baseline (Time/Steps)':<22} | {'Improved (Time/Steps)':<22} | {'Improvement':<10}"
    print("\n" + "=" * len(header))
    print(header)
    print("-" * len(header))
    
    total_b_time, total_i_time = 0, 0
    total_b_steps, total_i_steps = 0, 0
    total_cases = 0

    for name, path in datasets.items():
        formulas = load_dataset(path)
        if not formulas: continue
        
        print(f"\n--- {name} ---")
        for formula in formulas:
            # Baseline
            start = time.time()
            try:
                res_b, steps_b = prover.solve(formula)
            except:
                res_b, steps_b = "ERR", 0
            end = time.time()
            time_b = end - start

            # Improved
            start = time.time()
            try:
                res_i, steps_i = improved_prover.solve_improved(formula)
            except:
                res_i, steps_i = "ERR", 0
            end = time.time()
            time_i = end - start

            status_b = "P" if res_b is True else ("F" if res_b is False else "E")
            status_i = "P" if res_i is True else ("F" if res_i is False else "E")

            b_str = f"{status_b} {time_b*1000:6.2f}ms / {steps_b:3d}"
            i_str = f"{status_i} {time_i*1000:6.2f}ms / {steps_i:3d}"
            
            # Calculate improvement based on steps (often more stable than time for small cases)
            step_improve = f"{steps_b / steps_i:.1f}x" if steps_i > 0 else "N/A"

            print(f"{formula[:48]:<50} | {b_str:<22} | {i_str:<22} | {step_improve:<10}")
            
            if isinstance(res_b, bool): 
                total_b_time += time_b
                total_b_steps += steps_b
            if isinstance(res_i, bool): 
                total_i_time += time_i
                total_i_steps += steps_i
            total_cases += 1

    print("\n" + "=" * len(header))
    print(f"Summary for {total_cases} cases:")
    print(f"Baseline: {total_b_time*1000:8.2f}ms, {total_b_steps:6d} steps")
    print(f"Improved: {total_i_time*1000:8.2f}ms, {total_i_steps:6d} steps")
    if total_i_steps > 0:
        print(f"Overall Efficiency Gain (Steps): {total_b_steps / total_i_steps:.2f}x faster search")
    if total_i_time > 0:
        print(f"Overall Speedup (Time):          {total_b_time / total_i_time:.2f}x faster execution")
    print("=" * len(header) + "\n")

if __name__ == "__main__":
    run_benchmark()
