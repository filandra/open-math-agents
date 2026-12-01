import OMAStatements.S_mo_374371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  intro n x
  constructor
  · intro h i
    by_contra hcon
    rw [not_le] at hcon
    have htpos : 0 < -x i := by linarith
    set p : Polynomial ℝ := ∏ j ∈ (Finset.univ : Finset (Fin n)), (Polynomial.X + Polynomial.C (x j)) with hp
    have hcoeff : ∀ k : ℕ, k ≤ n → p.coeff k = (Finset.univ.val.map x).esymm (n - k) := by
      intro k hk
      rw [hp, Finset.prod_X_add_C_coeff _ _ (by simpa using hk), Finset.card_univ, Fintype.card_fin]
      exact (Finset.esymm_map_val x Finset.univ (n - k)).symm
    have hnat : p.natDegree = n := by
      rw [hp, Polynomial.natDegree_prod_of_monic]
      · simp
      · intro j _; exact Polynomial.monic_X_add_C _
    have heval : p.eval (-x i) = ∏ j ∈ (Finset.univ : Finset (Fin n)), ((-x i) + x j) := by
      rw [hp, Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun j _ => by simp
    have hsum : p.eval (-x i) = ∑ k ∈ Finset.range (n + 1), p.coeff k * (-x i) ^ k := by
      rw [Polynomial.eval_eq_sum_range, hnat]
    have hesymm0 : ∀ s : Multiset ℝ, s.esymm 0 = 1 := by
      intro s; simp [Multiset.esymm]
    have hpos : 0 < p.eval (-x i) := by
      rw [hsum]
      have hnn : ∀ k ∈ Finset.range (n + 1), 0 ≤ p.coeff k * (-x i) ^ k := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hc : 0 ≤ p.coeff k := by
          rw [hcoeff k (by omega)]
          by_cases h0 : n - k = 0
          · simp [h0, hesymm0]
          · exact h (n - k) (by omega) (Nat.sub_le n k)
        exact mul_nonneg hc (pow_nonneg (by linarith) _)
      have hle := Finset.single_le_sum hnn (Finset.mem_range.mpr (show n < n + 1 by omega))
      rw [hcoeff n (le_refl n), Nat.sub_self, hesymm0, one_mul] at hle
      exact lt_of_lt_of_le (pow_pos htpos n) hle
    have hzero : p.eval (-x i) = 0 := by
      rw [heval]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
    linarith
  · intro h j hj1 hjn
    rw [Finset.esymm_map_val]
    exact Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun i _ => h i
