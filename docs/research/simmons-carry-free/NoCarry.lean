import Mathlib
import Target

namespace Simmons

open Polynomial Finset

noncomputable def digitPolynomial (k : ℕ) : ℕ[X] :=
  ∑ i ∈ range (Nat.digits 10 k).length, monomial i ((Nat.digits 10 k).getD i 0)

theorem digitPolynomial_coeff (k i : ℕ) :
    (digitPolynomial k).coeff i = (Nat.digits 10 k).getD i 0 := by
  classical
  rw [digitPolynomial, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range]
  split
  · rfl
  · symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

private theorem coeff_mul_le {a b c d : ℕ[X]}
    (h₁ : ∀ i, a.coeff i ≤ b.coeff i) (h₂ : ∀ i, c.coeff i ≤ d.coeff i)
    (i : ℕ) : (a*c).coeff i ≤ (b*d).coeff i := by
  rw [coeff_mul, coeff_mul]
  exact sum_le_sum (fun ij _ => Nat.mul_le_mul (h₁ ij.1) (h₂ ij.2))

private theorem coeff_pow_le {a b : ℕ[X]}
    (h : ∀ i, a.coeff i ≤ b.coeff i) (n i : ℕ) : (a^n).coeff i ≤ (b^n).coeff i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    exact coeff_mul_le ih h i

private theorem coeff_four_ge (p : ℕ[X]) (i : ℕ) :
    p.coeff i ^ 4 ≤ (p^4).coeff (4*i) := by
  have h : ∀ n : ℕ, p.coeff i ^ n ≤ (p^n).coeff (n*i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ, Nat.succ_mul]
      rw [coeff_mul]
      exact (Nat.mul_le_mul ih (le_refl _)).trans
        (single_le_sum (f := fun z : ℕ × ℕ => (p^n).coeff z.1 * p.coeff z.2)
          (fun _ _ => Nat.zero_le _)
          (show (n*i,i) ∈ Finset.HasAntidiagonal.antidiagonal (n*i+i) by simp))
  exact h 4

theorem no_carry_binary_digits (p : ℕ[X]) (h : ∀ i, (p^4).coeff i < 10)
    (i : ℕ) : p.coeff i ≤ 1 := by
  by_contra! hi
  have hbig : 16 ≤ p.coeff i ^ 4 := Nat.pow_le_pow_left hi 4
  exact (not_lt_of_ge (hbig.trans (coeff_four_ge p i))) ((h (4*i)).trans_le (by decide))

theorem no_carry_no_interior (p : ℕ[X]) {i d : ℕ} (hi : 0 < i) (hid : i < d)
    (h₀ : 0 < p.coeff 0) (h_d : 0 < p.coeff d) (h : ∀ j, (p^4).coeff j < 10) :
    p.coeff i = 0 := by
  by_contra hzero
  let x : ℕ[X] := X^i
  let y : ℕ[X] := X^d
  have hsmall (j : ℕ) : (1+x+y).coeff j ≤ p.coeff j := by
    simp only [coeff_add, coeff_one, x, y, coeff_X_pow]
    by_cases hzeroIndex : j = 0
    · subst j
      simp [Ne.symm hi.ne', Ne.symm (hi.trans hid).ne']; omega
    by_cases hij : j = i
    · subst j
      simp [hi.ne', hid.ne]; omega
    by_cases hdj : j = d
    · subst j
      simp [hzeroIndex, hij]; omega
    simp [hzeroIndex, hij, hdj]
  have expansion : (1+x+y)^4 =
      12*x*y + (1+4*(x+y)+6*(x^2+y^2)+4*(x+y)^3+(x+y)^4) := by ring
  have hcoef : (12*x*y).coeff (i+d) = 12 := by
    rw [show 12*x*y = (12 : ℕ[X]) * X^(i+d) by simp [x, y, pow_add, mul_assoc]]
    simp
  have hb := coeff_pow_le hsmall 4 (i+d)
  rw [expansion, coeff_add, hcoef] at hb
  have := h (i+d)
  omega

theorem digitPolynomial_eval (k : ℕ) : (digitPolynomial k).eval 10 = k := by
  calc
    _ = Nat.ofDigits 10 (Nat.digits 10 k) := by
      rw [digitPolynomial, eval_finsetSum, Nat.ofDigits_eq_sum_mapIdx,
        List.mapIdx_eq_ofFn, List.sum_ofFn, Finset.sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp only [eval_monomial, List.getD_eq_getElem (Nat.digits 10 k) 0 i.isLt,
        List.get_eq_getElem]
    _ = k := Nat.ofDigits_digits 10 k

private theorem positive_units_of_palindrome (n : ℕ) (hn : 0 < n)
    (hp : decimalPalindrome n) : 0 < n % 10 := by
  let ds := Nat.digits 10 n
  have hnonempty : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlast : ds.getLast hnonempty ≠ 0 := Nat.getLast_digit_ne_zero 10 hn.ne'
  have heq : ds.reverse = ds := hp
  have hhead : ds.head? = some (ds.getLast hnonempty) := by
    simpa only [heq, List.getLast?_eq_some_getLast hnonempty] using
      (List.head?_reverse (l := ds))
  have hunit : n % 10 = ds.getLast hnonempty := by
    rw [← Nat.head!_digits (b := 10) (n := n) (by decide)]
    change ds.head! = _
    rw [List.head!_eq_head?_getD, hhead]
    rfl
  omega

/-- A palindromic fourth power requiring no base-ten carries has the standard
root, even if no palindrome condition is imposed on the root. -/
theorem no_carry_classifies (k : ℕ) (hk : 0 < k) (hp : decimalPalindrome (k^4))
    (hcarry : ∀ i, ((digitPolynomial k)^4).coeff i < 10) :
    k = 1 ∨ ∃ d : ℕ, 1 ≤ d ∧ k = 10^d + 1 := by
  let p := digitPolynomial k
  let ds := Nat.digits 10 k
  let d := ds.length - 1
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk.ne'
  have hdLen : ds.length = d + 1 := by
    have := List.length_pos_of_ne_nil hne
    dsimp [d]
    omega
  have hp0 : 0 < p.coeff 0 := by
    have hunit := positive_units_of_palindrome (k^4) (by positivity) hp
    rw [Nat.pow_mod] at hunit
    rw [digitPolynomial_coeff, Nat.getD_digits _ _ (by decide : 2 ≤ 10)]
    simp only [pow_zero, Nat.div_one]
    by_contra! hzero
    have hz : k % 10 = 0 := by omega
    simp [hz] at hunit
  have hpd : 0 < p.coeff d := by
    have hl := Nat.getLast_digit_ne_zero 10 hk.ne'
    rw [List.getLast_eq_getElem] at hl
    rw [digitPolynomial_coeff, show Nat.digits 10 k = ds by rfl,
      List.getD_eq_getElem (l := ds) (d := 0) (n := d) (by omega)]
    exact Nat.pos_of_ne_zero hl
  have hb (i : ℕ) : p.coeff i ≤ 1 := no_carry_binary_digits p hcarry i
  have hzero : p.coeff 0 = 1 := by have := hb 0; omega
  have htop : p.coeff d = 1 := by have := hb d; omega
  have hout (i : ℕ) (hi : d < i) : p.coeff i = 0 := by
    rw [digitPolynomial_coeff, show Nat.digits 10 k = ds by rfl,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  have hv : p.eval 10 = k := digitPolynomial_eval k
  by_cases hd : d = 0
  · left
    have heq : p = 1 := by
      ext i
      rw [coeff_one]
      split
      · next hi => simpa only [hi] using hzero
      · next hi => exact hout i (by omega)
    simpa [heq] using hv.symm
  · right
    refine ⟨d, Nat.pos_of_ne_zero hd, ?_⟩
    have heq : p = 1 + X^d := by
      ext i
      rw [coeff_add, coeff_one, coeff_X_pow]
      by_cases hi : i = 0
      · subst i
        simpa [Ne.symm hd] using hzero
      by_cases hid : i = d
      · subst i
        simpa [hd] using htop
      have hz : p.coeff i = 0 := by
        rcases lt_or_gt_of_ne hid with hl | hg
        · exact no_carry_no_interior p (Nat.pos_of_ne_zero hi) hl hp0 hpd hcarry
        · exact hout i hg
      simp [hi, hid, hz]
    simpa [heq, Nat.add_comm] using hv.symm

theorem nonstandard_palindrome_requires_carry (k : ℕ) (hk : 0 < k)
    (hp : decimalPalindrome (k^4)) (hfamily : ¬(k = 1 ∨ ∃ d : ℕ, 1 ≤ d ∧ k = 10^d + 1)) :
    ∃ i, 10 ≤ ((digitPolynomial k)^4).coeff i := by
  by_contra! h
  exact hfamily (no_carry_classifies k hk hp h)

end Simmons

#print axioms Simmons.no_carry_classifies
#print axioms Simmons.nonstandard_palindrome_requires_carry
