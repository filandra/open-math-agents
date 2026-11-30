import OMAStatements.S_mo_223803

open Polynomial OMA.S_mo_223803

lemma mir_natDegree_le {p i : ℕ} (hNT : Nontrivial (ZMod p)) (Y : (ZMod p)[X])
    (hY : Y.natDegree ≤ 1) (hp : 1 ≤ p) : (mir p i Y).natDegree ≤ p - 1 := by
  haveI := hNT
  simp only [mir]
  refine Polynomial.natDegree_sum_le_of_forall_le (fun k : ℕ => C ((k : ZMod p) ^ (i - 1)) * Y ^ k) ?_
  intro k hk
  rw [Finset.mem_Icc] at hk
  calc (C ((k : ZMod p) ^ (i - 1)) * Y ^ k).natDegree
      ≤ (C ((k : ZMod p) ^ (i - 1))).natDegree + (Y ^ k).natDegree := natDegree_mul_le
    _ ≤ 0 + k * Y.natDegree := add_le_add (natDegree_C _).le natDegree_pow_le
    _ ≤ k * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left k hY) 0
    _ = k := Nat.mul_one k
    _ ≤ p - 1 := hk.2

lemma mirRel_of_coeffs {p : ℕ} (hp2 : 1 < p)
    (h : ∀ n : ℕ, n < 2 * p + 1 →
      ((mir p (p - 1) X) ^ 2).coeff n =
        (-2 * X ^ p * mir p (p - 2) X - 2 * (1 - X ^ p) * mir p (p - 2) (1 - X)).coeff n) :
    MirRel p := by
  haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  have hp : 1 ≤ p := by omega
  have hX : (X : (ZMod p)[X]).natDegree ≤ 1 := natDegree_X.le
  have h1X : ((1 : (ZMod p)[X]) - X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_one, natDegree_X]
    norm_num
  have hmX : ∀ i : ℕ, (mir p i X).natDegree ≤ p - 1 := fun i => mir_natDegree_le ‹_› X hX hp
  have hm1 : (mir p (p - 2) (1 - X)).natDegree ≤ p - 1 := mir_natDegree_le ‹_› (1 - X) h1X hp
  have hmir2 : (mir p (p - 2) X).natDegree ≤ p - 1 := hmX (p - 2)
  have hconst : ((-2 : (ZMod p)[X])).natDegree ≤ 0 := by simp
  have hconst2 : ((2 : (ZMod p)[X])).natDegree ≤ 0 := by simp
  have hL : ((mir p (p - 1) X) ^ 2).natDegree ≤ 2 * p := by
    refine (natDegree_pow_le).trans ?_
    have h2 : 2 * (mir p (p - 1) X).natDegree ≤ 2 * (p - 1) :=
      Nat.mul_le_mul_left 2 (hmX (p - 1))
    omega
  have hR : (-2 * X ^ p * mir p (p - 2) X -
      2 * (1 - X ^ p) * mir p (p - 2) (1 - X)).natDegree ≤ 2 * p := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : ((-2 : (ZMod p)[X]) * X ^ p).natDegree ≤ p := by
        refine (natDegree_mul_le).trans ?_
        rw [natDegree_X_pow]
        omega
      refine (natDegree_mul_le).trans ?_
      omega
    · have h2 : ((1 : (ZMod p)[X]) - X ^ p).natDegree ≤ p := by
        refine (natDegree_sub_le _ _).trans ?_
        rw [natDegree_one, natDegree_X_pow]
        norm_num
      have h3 : ((2 : (ZMod p)[X]) * (1 - X ^ p)).natDegree ≤ p := by
        refine (natDegree_mul_le).trans ?_
        omega
      refine (natDegree_mul_le).trans ?_
      omega
  refine Polynomial.ext fun n => ?_
  by_cases hn : n < 2 * p + 1
  · exact h n hn
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  fin_cases hp
  all_goals
    refine mirRel_of_coeffs (by norm_num) ?_
    intro n hn
    interval_cases n <;>
      simp [mir, coeff_mul, coeff_X_pow, ← Nat.cast_pow, pow_two, coeff_sub, coeff_neg,
        coeff_add] <;>
      decide
