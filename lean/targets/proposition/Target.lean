import Mathlib

def wishpool_target_prop : Prop :=
  ∀ length : ℕ, 0 < length →
    ∃ first step : ℕ, 2 ≤ first ∧ 0 < step ∧
      ∀ offset : ℕ, offset < length →
        let n := first + offset * step
        n ∣ Finset.sum (Finset.Icc 1 n) Nat.fib
