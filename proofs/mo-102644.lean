import OMAStatements.S_mo_102644


theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    show -(-x) = x
    simp
  · intro x
    show 2 - (2 - x) = x
    ring
  · intro x
    show 2 - (-x) = x + 2
    ring
  · intro x
    have uniq : ∀ y z : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 → OMA.S_mo_102644.orbit x y → OMA.S_mo_102644.orbit x z → y = z := by
      intro y z hy0 hy1 hz0 hz1 h1 h2
      obtain ⟨k1, h1⟩ := h1
      obtain ⟨k2, h2⟩ := h2
      have cast01 : ∀ d : ℤ, (-1 : ℝ) ≤ 2 * (d : ℝ) → 2 * (d : ℝ) ≤ 1 → d = 0 := by
        intro d hd0 hd1
        have h1 : (d : ℝ) < 1 := by linarith
        have h2 : (-1 : ℝ) < (d : ℝ) := by linarith
        have h1' : d < 1 := by exact_mod_cast h1
        have h2' : (-1 : ℤ) < d := by exact_mod_cast h2
        omega
      have castsum : ∀ d : ℤ, 0 ≤ 2 * (d : ℝ) → 2 * (d : ℝ) ≤ 2 → d = 0 ∨ d = 1 := by
        intro d hd0 hd1
        have h1 : (d : ℝ) ≤ 1 := by linarith
        have h2 : (0 : ℝ) ≤ (d : ℝ) := by linarith
        have h1' : d ≤ 1 := by exact_mod_cast h1
        have h2' : (0 : ℤ) ≤ d := by exact_mod_cast h2
        omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · -- x = y + 2k1 = z + 2k2  →  y - z = 2(k2 - k1)
        have hd : y - z = 2 * ((k2 - k1 : ℤ) : ℝ) := by push_cast; linarith
        have h0 : k2 - k1 = 0 := cast01 (k2 - k1) (by linarith) (by linarith)
        have hd0 : y - z = 0 := by rw [hd, h0]; norm_num
        linarith
      · -- x = y + 2k1 = -z + 2k2  →  y + z = 2(k2 - k1)
        have hd : y + z = 2 * ((k2 - k1 : ℤ) : ℝ) := by push_cast; linarith
        rcases castsum (k2 - k1) (by linarith) (by linarith) with h0 | h0
        · have hd0 : y + z = 0 := by rw [hd, h0]; norm_num
          linarith
        · have hd2 : y + z = 2 := by rw [hd, h0]; norm_num
          linarith
      · -- x = -y + 2k1 = z + 2k2  →  y + z = 2(k1 - k2)
        have hd : y + z = 2 * ((k1 - k2 : ℤ) : ℝ) := by push_cast; linarith
        rcases castsum (k1 - k2) (by linarith) (by linarith) with h0 | h0
        · have hd0 : y + z = 0 := by rw [hd, h0]; norm_num
          linarith
        · have hd2 : y + z = 2 := by rw [hd, h0]; norm_num
          linarith
      · -- x = -y + 2k1 = -z + 2k2  →  z - y = 2(k2 - k1)
        have hd : z - y = 2 * ((k2 - k1 : ℤ) : ℝ) := by push_cast; linarith
        have h0 : k2 - k1 = 0 := cast01 (k2 - k1) (by linarith) (by linarith)
        have hd0 : z - y = 0 := by rw [hd, h0]; norm_num
        linarith
    set m : ℤ := ⌊x / 2⌋ with hm_def
    have hmle : (m : ℝ) ≤ x / 2 := Int.floor_le (x / 2)
    have hmlt : x / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x / 2)
    set r : ℝ := x - 2 * (m : ℝ) with hr_def
    have h0 : 0 ≤ r := by linarith
    have h2 : r < 2 := by linarith
    by_cases hle : r ≤ 1
    · have hEx : OMA.S_mo_102644.orbit x r := ⟨m, Or.inl (by rw [hr_def]; linarith)⟩
      refine ⟨r, ⟨⟨h0, hle⟩, hEx⟩, ?_⟩
      intro y ⟨⟨hy0, hy1⟩, hy_orbit⟩
      exact (uniq r y h0 hle hy0 hy1 hEx hy_orbit).symm
    · have h1r : 1 < r := by linarith
      have hEx : OMA.S_mo_102644.orbit x (2 - r) := ⟨m + 1, Or.inr (by rw [hr_def]; push_cast; linarith)⟩
      refine ⟨2 - r, ⟨⟨by linarith, by linarith⟩, hEx⟩, ?_⟩
      intro y ⟨⟨hy0, hy1⟩, hy_orbit⟩
      exact (uniq (2 - r) y (by linarith) (by linarith) hy0 hy1 hEx hy_orbit).symm
