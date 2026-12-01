import OMAStatements.S_mo_194409

open Finset ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  refine ⟨?_, ?_⟩
  · intro w hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num : (7 : ℕ) ≠ 0)] at hw
      exact zero_ne_one hw
    have hn1 : ‖w‖ = 1 := by
      have h7 : ‖w‖ ^ 7 = 1 := by rw [← norm_pow, hw, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num : (7 : ℕ) ≠ 0)).mp h7
    have hns : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq, hn1]; norm_num
    have hconj : conj w = w⁻¹ := by
      have h : w * conj w = 1 := by rw [Complex.mul_conj, hns]; norm_num
      exact eq_inv_of_mul_eq_one_right h
    have hinv1 : w⁻¹ = w ^ 6 := by
      have h : w * w ^ 6 = 1 := by linear_combination hw
      exact (eq_inv_of_mul_eq_one_right h).symm
    have hinv3 : w⁻¹ ^ 3 = w ^ 4 := by
      rw [hinv1, ← pow_mul, show 6 * 3 = 18 from rfl,
        show (18 : ℕ) = 7 * 2 + 4 from rfl, pow_add, pow_mul, hw, one_pow, one_mul]
    have h9 : w ^ 9 = w ^ 2 := by
      rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add, hw, one_mul]
    have hc7 : conj (w ^ 3 + w + 1) = w ^ 4 + w ^ 6 + 1 := by
      rw [map_add, map_add, map_pow, map_one, hconj, hinv3, hinv1]
    by_cases h1 : w = 1
    · subst h1
      refine ⟨9, ?_⟩
      rw [Complex.sq_norm]
      norm_num [Complex.normSq_apply]
    · have hsum : ∑ i ∈ range 7, w ^ i = 0 := by
        rw [geom_sum_eq h1 7, hw, sub_self, zero_div]
      have hsumexp : ∑ i ∈ range 7, w ^ i = 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
        ring
      rw [hsumexp] at hsum
      have hS : w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 = -1 := by
        linear_combination hsum
      have hprod : (w ^ 3 + w + 1) * conj (w ^ 3 + w + 1) =
          3 + (w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6) := by
        rw [hc7]
        linear_combination 2 * hw + h9
      have hfin : (w ^ 3 + w + 1) * conj (w ^ 3 + w + 1) = 2 := by
        rw [hprod]; linear_combination hS
      have hns2 : Complex.normSq (w ^ 3 + w + 1) = 2 := by
        have h := Complex.mul_conj (w ^ 3 + w + 1)
        rw [hfin] at h
        exact_mod_cast h.symm
      exact ⟨2, by rw [Complex.sq_norm]; exact_mod_cast hns2⟩
  · intro w hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num : (13 : ℕ) ≠ 0)] at hw
      exact zero_ne_one hw
    have hn1 : ‖w‖ = 1 := by
      have h13 : ‖w‖ ^ 13 = 1 := by rw [← norm_pow, hw, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num : (13 : ℕ) ≠ 0)).mp h13
    have hns : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq, hn1]; norm_num
    have hconj : conj w = w⁻¹ := by
      have h : w * conj w = 1 := by rw [Complex.mul_conj, hns]; norm_num
      exact eq_inv_of_mul_eq_one_right h
    have hinv1 : w⁻¹ = w ^ 12 := by
      have h : w * w ^ 12 = 1 := by linear_combination hw
      exact (eq_inv_of_mul_eq_one_right h).symm
    have hinv2 : w⁻¹ ^ 2 = w ^ 11 := by
      rw [hinv1, ← pow_mul, show 12 * 2 = 24 from rfl,
        show (24 : ℕ) = 13 + 11 from rfl, pow_add, hw, one_mul]
    have hinv5 : w⁻¹ ^ 5 = w ^ 8 := by
      rw [hinv1, ← pow_mul, show 12 * 5 = 60 from rfl,
        show (60 : ℕ) = 13 * 4 + 8 from rfl, pow_add, pow_mul, hw, one_pow, one_mul]
    have hinv6 : w⁻¹ ^ 6 = w ^ 7 := by
      rw [hinv1, ← pow_mul, show 12 * 6 = 72 from rfl,
        show (72 : ℕ) = 13 * 5 + 7 from rfl, pow_add, pow_mul, hw, one_pow, one_mul]
    have h14 : w ^ 14 = w := by
      rw [show (14 : ℕ) = 13 + 1 from rfl, pow_add, hw, one_mul, pow_one]
    have h16 : w ^ 16 = w ^ 3 := by
      rw [show (16 : ℕ) = 13 + 3 from rfl, pow_add, hw, one_mul]
    have h17 : w ^ 17 = w ^ 4 := by
      rw [show (17 : ℕ) = 13 + 4 from rfl, pow_add, hw, one_mul]
    have hc13 : conj (w ^ 6 + w ^ 5 + w ^ 2 + 1) = w ^ 7 + w ^ 8 + w ^ 11 + 1 := by
      rw [map_add, map_add, map_add, map_pow, map_pow, map_pow, map_one, hconj, hinv6, hinv5, hinv2]
    by_cases h1 : w = 1
    · subst h1
      refine ⟨16, ?_⟩
      rw [Complex.sq_norm]
      norm_num [Complex.normSq_apply]
    · have hsum : ∑ i ∈ range 13, w ^ i = 0 := by
        rw [geom_sum_eq h1 13, hw, sub_self, zero_div]
      have hsumexp : ∑ i ∈ range 13, w ^ i =
          1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10 + w ^ 11 + w ^ 12 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
        ring
      rw [hsumexp] at hsum
      have hS : w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10 + w ^ 11 + w ^ 12 = -1 := by
        linear_combination hsum
      have hprod : (w ^ 6 + w ^ 5 + w ^ 2 + 1) * conj (w ^ 6 + w ^ 5 + w ^ 2 + 1) =
          4 + (w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10 + w ^ 11 + w ^ 12) := by
        rw [hc13]
        linear_combination 3 * hw + h14 + h16 + h17
      have hfin : (w ^ 6 + w ^ 5 + w ^ 2 + 1) * conj (w ^ 6 + w ^ 5 + w ^ 2 + 1) = 3 := by
        rw [hprod]; linear_combination hS
      have hns2 : Complex.normSq (w ^ 6 + w ^ 5 + w ^ 2 + 1) = 3 := by
        have h := Complex.mul_conj (w ^ 6 + w ^ 5 + w ^ 2 + 1)
        rw [hfin] at h
        exact_mod_cast h.symm
      exact ⟨3, by rw [Complex.sq_norm]; exact_mod_cast hns2⟩
