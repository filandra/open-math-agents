import OMAStatements.S_mo_425498

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  refine ⟨?_, ?_⟩
  · intro a b x y hx0 hx1 hy0 hy1
    -- for c and z ∈ [0,1]: min c 0 ≤ c*z ≤ max c 0
    have key : ∀ (c z : ℝ), 0 ≤ z → z ≤ 1 → min c 0 ≤ c * z ∧ c * z ≤ max c 0 := by
      intro c z hz0 hz1
      have h1 : c * z ≤ max c 0 := by
        rcases le_total c 0 with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      have h2 : min c 0 ≤ c * z := by
        rcases le_total c 0 with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
      exact ⟨h2, h1⟩
    have ka := key a x hx0 hx1
    have kb := key b y hy0 hy1
    set t := a * x + b * y with ht
    rcases le_total 0 a with ha | ha
    · rcases le_total 0 b with hb | hb
      · -- a ≥ 0, b ≥ 0 : diagonal u = v, range [0, a+b]
        have hmaxa : max a 0 = a := max_eq_left ha
        have hmaxb : max b 0 = b := max_eq_left hb
        have hmina : min a 0 = 0 := min_eq_right ha
        have hminb : min b 0 = 0 := min_eq_right hb
        rw [hmaxa] at ka; rw [hmaxb] at kb; rw [hmina] at ka; rw [hminb] at kb
        have ht0 : 0 ≤ t := by linarith [ka.1, kb.1]
        have ht1 : t ≤ a + b := by linarith [ka.2, kb.2]
        by_cases hz : a + b = 0
        · have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          refine ⟨0, 0, le_refl _, by norm_num, le_refl _, by norm_num, Or.inl rfl, ?_⟩
          simp [ha0, hb0, ht]
        · have hab : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hz)
          have hu0 : 0 ≤ t / (a + b) := div_nonneg ht0 (le_of_lt hab)
          have hu1 : t / (a + b) ≤ 1 := (div_le_one hab).mpr ht1
          have hcalc : a * (t / (a + b)) + b * (t / (a + b)) = t := by
            have hne : a + b ≠ 0 := ne_of_gt hab
            calc a * (t / (a + b)) + b * (t / (a + b)) = (a + b) * t / (a + b) := by ring
              _ = t := mul_div_cancel_left₀ t hne
          refine ⟨t / (a + b), t / (a + b), hu0, hu1, hu0, hu1, Or.inl rfl, hcalc⟩
      · -- a ≥ 0, b ≤ 0 : diagonal u + v = 1, range [b, a]
        have hmaxa : max a 0 = a := max_eq_left ha
        have hmaxb : max b 0 = 0 := max_eq_right hb
        have hmina : min a 0 = 0 := min_eq_right ha
        have hminb : min b 0 = b := min_eq_left hb
        rw [hmaxa] at ka; rw [hmaxb] at kb; rw [hmina] at ka; rw [hminb] at kb
        have ht0 : b ≤ t := by linarith [ka.1, kb.1]
        have ht1 : t ≤ a := by linarith [ka.2, kb.2]
        by_cases hz : a = b
        · have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          refine ⟨1, 0, by norm_num, by norm_num, le_refl _, by norm_num, Or.inr (by norm_num), ?_⟩
          simp [ha0, hb0, ht]
        · have hba : b < a := lt_of_le_of_ne (by linarith) (Ne.symm hz)
          have hpos : 0 < a - b := sub_pos.mpr hba
          have hne : a - b ≠ 0 := ne_of_gt hpos
          set u := (t - b) / (a - b) with hu
          have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hpos)
          have hu1 : u ≤ 1 := (div_le_one hpos).mpr (by linarith)
          have hcalc : a * u + b * (1 - u) = t := by
            have h1 : a * u + b * (1 - u) = b + (t - b) * ((a - b) / (a - b)) := by
              rw [hu]; ring
            rw [h1, div_self hne, mul_one]
            ring
          refine ⟨u, 1 - u, hu0, hu1, by linarith, by linarith, Or.inr (by ring), hcalc⟩
    · rcases le_total 0 b with hb | hb
      · -- a ≤ 0, b ≥ 0 : diagonal u + v = 1, range [a, b]
        have hmaxa : max a 0 = 0 := max_eq_right ha
        have hmaxb : max b 0 = b := max_eq_left hb
        have hmina : min a 0 = a := min_eq_left ha
        have hminb : min b 0 = 0 := min_eq_right hb
        rw [hmaxa] at ka; rw [hmaxb] at kb; rw [hmina] at ka; rw [hminb] at kb
        have ht0 : a ≤ t := by linarith [ka.1, kb.1]
        have ht1 : t ≤ b := by linarith [ka.2, kb.2]
        by_cases hz : a = b
        · have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          refine ⟨1, 0, by norm_num, by norm_num, le_refl _, by norm_num, Or.inr (by norm_num), ?_⟩
          simp [ha0, hb0, ht]
        · have hab' : a < b := lt_of_le_of_ne (by linarith) hz
          have hpos : 0 < b - a := sub_pos.mpr hab'
          have hne : b - a ≠ 0 := ne_of_gt hpos
          set u := (t - a) / (b - a) with hu
          have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hpos)
          have hu1 : u ≤ 1 := (div_le_one hpos).mpr (by linarith)
          have hcalc : a * (1 - u) + b * u = t := by
            have h1 : a * (1 - u) + b * u = a + (t - a) * ((b - a) / (b - a)) := by
              rw [hu]; ring
            rw [h1, div_self hne, mul_one]
            ring
          refine ⟨1 - u, u, by linarith, by linarith, hu0, hu1, Or.inr (by ring), hcalc⟩
      · -- a ≤ 0, b ≤ 0 : diagonal u = v, range [a+b, 0]
        have hmaxa : max a 0 = 0 := max_eq_right ha
        have hmaxb : max b 0 = 0 := max_eq_right hb
        have hmina : min a 0 = a := min_eq_left ha
        have hminb : min b 0 = b := min_eq_left hb
        rw [hmaxa] at ka; rw [hmaxb] at kb; rw [hmina] at ka; rw [hminb] at kb
        have ht0 : a + b ≤ t := by linarith [ka.1, kb.1]
        have ht1 : t ≤ 0 := by linarith [ka.2, kb.2]
        by_cases hz : a + b = 0
        · have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          refine ⟨0, 0, le_refl _, by norm_num, le_refl _, by norm_num, Or.inl rfl, ?_⟩
          simp [ha0, hb0, ht]
        · have hab : a + b < 0 := lt_of_le_of_ne (by linarith) hz
          have hne : a + b ≠ 0 := ne_of_lt hab
          have hu0 : 0 ≤ t / (a + b) :=
            div_nonneg_iff.mpr (Or.inr ⟨ht1, le_of_lt hab⟩)
          have hu1 : t / (a + b) ≤ 1 :=
            (div_le_iff_of_neg hab).mpr (by linarith)
          have hcalc : a * (t / (a + b)) + b * (t / (a + b)) = t := by
            calc a * (t / (a + b)) + b * (t / (a + b)) = (a + b) * t / (a + b) := by ring
              _ = t := mul_div_cancel_left₀ t hne
          refine ⟨t / (a + b), t / (a + b), hu0, hu1, hu0, hu1, Or.inl rfl, hcalc⟩
  · -- 2 * Real.sqrt 2 < 4
    have h : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
