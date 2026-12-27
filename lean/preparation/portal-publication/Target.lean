import Mathlib.Data.Nat.Digits.Defs

def decimalPalindrome (x : ℕ) : Prop :=
  (Nat.digits 10 x).reverse = Nat.digits 10 x

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 0 < k → decimalPalindrome (k ^ 4) →
    k = 1 ∨ ∃ j : ℕ, 1 ≤ j ∧ k = 10 ^ j + 1
