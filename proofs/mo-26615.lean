import OMAStatements.S_mo_26615

open OMA.S_mo_26615

theorem OMA.solution : type_of% @OMA.S_mo_26615.main := by
  refine ⟨49/1000000, by norm_num, ?_⟩
  intro x y h0 hδ
  have hf0 : f 0 0 = 0 := by simp [f]
  rw [hf0]
  by_cases hx : x ≤ 0
  · -- x ≤ 0: the last term is nonnegative, others positive somewhere
    have h1 : 0 ≤ -10000 * x * y ^ 8 := by
      have hx' : 0 ≤ -x := by linarith
      have hy8 : 0 ≤ y ^ 8 := (show Even 8 by decide).pow_nonneg y
      have h : 0 ≤ (-x) * y ^ 8 := mul_nonneg hx' hy8
      nlinarith
    have h2 : 0 < x ^ 10 + x ^ 2 * y ^ 2 + y ^ 10 := by
      rcases eq_or_ne x 0 with rfl | hx0
      · have hy0 : y ≠ 0 := by
          intro rfl; simp at h0
        have hy10 : 0 < y ^ 10 := (show Even 10 by decide).pow_pos hy0
        have hred : (0:ℝ) ^ 10 + 0 ^ 2 * y ^ 2 + y ^ 10 = y ^ 10 := by ring
        rw [hred]; exact hy10
      · have hx10 : 0 < x ^ 10 := (show Even 10 by decide).pow_pos hx0
        have hxy : 0 ≤ x ^ 2 * y ^ 2 := mul_nonneg (sq_nonneg x) (sq_nonneg y)
        have hy10n : 0 ≤ y ^ 10 := (show Even 10 by decide).pow_nonneg y
        nlinarith [hx10, hxy, hy10n]
    have hfxy : f x y = x ^ 10 + x ^ 2 * y ^ 2 + y ^ 10 - 10000 * x * y ^ 8 := rfl
    nlinarith [h1, h2, hfxy]
  · push Not at hx
    by_cases hcase : 20000 * y ^ 6 ≤ x
    · -- case A: 10000 x y^8 ≤ x^2 y^2 / 2
      have hkey : 10000 * x * y ^ 8 ≤ x ^ 2 * y ^ 2 / 2 := by
        have h10000 : 10000 * y ^ 6 ≤ x / 2 := by linarith
        have hxy2 : 0 ≤ x * y ^ 2 := by
          have : 0 ≤ y ^ 2 := sq_nonneg y
          exact mul_nonneg (le_of_lt hx) this
        calc 10000 * x * y ^ 8 = (x * y ^ 2) * (10000 * y ^ 6) := by ring
          _ ≤ (x * y ^ 2) * (x / 2) := mul_le_mul_of_nonneg_left h10000 hxy2
          _ = x ^ 2 * y ^ 2 / 2 := by ring
      have hx10 : 0 < x ^ 10 := pow_pos hx 10
      have hfxy : f x y = x ^ 10 + x ^ 2 * y ^ 2 + y ^ 10 - 10000 * x * y ^ 8 := rfl
      have hy10n : 0 ≤ y ^ 10 := (show Even 10 by decide).pow_nonneg y
      nlinarith [hkey, hx10, hy10n, sq_nonneg (x * y)]
    · -- case B: x < 20000 y^6
      push Not at hcase
      have hy0 : y ≠ 0 := by
        intro rfl
        simp at hcase
        linarith
      have hy2 : y ^ 2 < 49/1000000 := by
        have hle : y ^ 2 ≤ x ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg x)
        linarith
      have hy4 : y ^ 4 < 2401/1000000000000 := by
        have hsq : y ^ 4 = (y ^ 2) ^ 2 := by ring
        have hy2n : 0 ≤ y ^ 2 := sq_nonneg y
        nlinarith [hy2, hy2n]
      have hkey : 200000000 * y ^ 4 < 1 := by
        nlinarith [hy4]
      have hy10 : 0 < y ^ 10 := (show Even 10 by decide).pow_pos hy0
      have hy14 : 200000000 * y ^ 14 ≤ y ^ 10 := by
        have heq : 200000000 * y ^ 14 = y ^ 10 * (200000000 * y ^ 4) := by ring
        have hy10n : 0 ≤ y ^ 10 := le_of_lt hy10
        nlinarith [heq, hkey, hy10n]
      have hbig : 10000 * x * y ^ 8 ≤ 200000000 * y ^ 14 := by
        have hy8 : 0 ≤ y ^ 8 := (show Even 8 by decide).pow_nonneg y
        nlinarith [hcase, hy8]
      have hx10 : 0 < x ^ 10 := pow_pos hx 10
      have hfxy : f x y = x ^ 10 + x ^ 2 * y ^ 2 + y ^ 10 - 10000 * x * y ^ 8 := rfl
      nlinarith [hbig, hy14, hx10, hy10]
