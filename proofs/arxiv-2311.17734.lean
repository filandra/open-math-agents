import OMAStatements.S_arxiv_2311_17734

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17734.main := by
  intro d hd
  set o : Fin d := ⟨0, by omega⟩ with ho_def
  set pos : Fin (d - 1) → Fin d := fun i => ⟨i.val + 1, by omega⟩ with hpos_def
  have hpos0 : ∀ i : Fin (d - 1), pos i ≠ o := by
    intro i h
    have h' : i.val + 1 = 0 := Fin.ext_iff.mp h
    omega
  have h0pos : ∀ i : Fin (d - 1), o ≠ pos i := fun i => (hpos0 i).symm
  have hposinj : Function.Injective pos := by
    intro i j h
    have h' : i.val + 1 = j.val + 1 := Fin.ext_iff.mp h
    exact Fin.ext (by omega)
  set a : ℝ := (Real.sqrt 3)⁻¹ with ha_def
  set b : ℝ := Real.sqrt 2 * (Real.sqrt 3)⁻¹ with hb_def
  have ha2 : a ^ 2 = 1 / 3 := by
    rw [ha_def, inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]; norm_num
  have hb2 : b ^ 2 = 2 / 3 := by
    rw [hb_def, mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), inv_pow,
      Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]; norm_num
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [ha2, hb2]; norm_num
  have hbne : b ≠ 0 := ne_of_gt (by rw [hb_def]; positivity)
  set e : Fin d → EuclideanSpace ℝ (Fin d) := fun j => EuclideanSpace.single j 1 with he_def
  have hein : ∀ p q : Fin d, inner ℝ (e p) (e q) = if p = q then (1:ℝ) else 0 := by
    intro p q; rw [he_def, EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
  set u : Fin (d - 1) → EuclideanSpace ℝ (Fin d) := fun i => a • e o + b • e (pos i) with hu_def
  set v : Fin (d - 1) → EuclideanSpace ℝ (Fin d) := fun i => a • e o - b • e (pos i) with hv_def
  have hu_inner : ∀ i j : Fin (d - 1),
      inner ℝ (u i) (u j) = a ^ 2 + if pos i = pos j then b ^ 2 else 0 := by
    intro i j
    rw [hu_def]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hein,
      hpos0, h0pos, starRingEnd_apply, star_trivial, ite_true, ite_false]
    split_ifs <;> ring
  have hv_inner : ∀ i j : Fin (d - 1),
      inner ℝ (v i) (v j) = a ^ 2 + if pos i = pos j then b ^ 2 else 0 := by
    intro i j
    rw [hv_def]
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_sub_left,
      inner_smul_left, inner_smul_right, hein, hpos0, h0pos, starRingEnd_apply, star_trivial,
      ite_true, ite_false]
    split_ifs <;> ring
  have huv_inner : ∀ i j : Fin (d - 1),
      inner ℝ (u i) (v j) = a ^ 2 - if pos i = pos j then b ^ 2 else 0 := by
    intro i j
    rw [hu_def, hv_def]
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, hein,
      hpos0, h0pos, starRingEnd_apply, star_trivial, ite_true, ite_false]
    split_ifs <;> ring
  have huv : ∀ i j : Fin (d - 1), u i ≠ v j := by
    intro i j h
    have h2 : inner ℝ (u i) (e (pos i)) = inner ℝ (v j) (e (pos i)) := by rw [h]
    rw [hu_def, hv_def] at h2
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_sub_left,
      inner_smul_left, hein, h0pos, hpos0, starRingEnd_apply, star_trivial, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, mul_one] at h2
    by_cases hc : pos j = pos i
    · rw [if_pos hc] at h2
      have hb0 : b = 0 := by linarith
      exact hbne hb0
    · rw [if_neg hc] at h2
      have hb0 : b = 0 := by linarith
      exact hbne hb0
  have huinj : Function.Injective u := by
    intro i j h
    have h2 : inner ℝ (u i) (e (pos i)) = inner ℝ (u j) (e (pos i)) := by rw [h]
    rw [hu_def] at h2
    simp only [inner_add_left, inner_add_right, inner_smul_left, hein, h0pos, hpos0,
      starRingEnd_apply, star_trivial, ite_true, ite_false, mul_zero, zero_mul, add_zero,
      mul_one] at h2
    by_cases hc : pos j = pos i
    · exact (hposinj hc).symm
    · rw [if_neg hc] at h2
      have hb0 : b = 0 := by linarith
      exact (hbne hb0).elim
  have hvinj : Function.Injective v := by
    intro i j h
    have h2 : inner ℝ (v i) (e (pos i)) = inner ℝ (v j) (e (pos i)) := by rw [h]
    rw [hv_def] at h2
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_sub_left,
      inner_smul_left, hein, h0pos, hpos0, starRingEnd_apply, star_trivial, ite_true, ite_false,
      mul_zero, zero_mul, sub_zero, mul_one] at h2
    by_cases hc : pos j = pos i
    · exact (hposinj hc).symm
    · rw [if_neg hc] at h2
      have hb0 : b = 0 := by linarith
      exact (hbne hb0).elim
  have hdisj : Disjoint (Finset.univ.image u) (Finset.univ.image v) := by
    rw [Finset.disjoint_left]
    intro x hx hxv
    rw [Finset.mem_image] at hx hxv
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨j, _, hjv⟩ := hxv
    exact huv i j hjv.symm
  refine ⟨Finset.univ.image u ∪ Finset.univ.image v, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ huinj,
      Finset.card_image_of_injective _ hvinj, Finset.card_univ, Fintype.card_fin]
    omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · rw [norm_eq_sqrt_real_inner, hu_inner, if_pos rfl, hab, Real.sqrt_one]
    · rw [norm_eq_sqrt_real_inner, hv_inner, if_pos rfl, hab, Real.sqrt_one]
  · intro x hx y hy hxy
    simp only [Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · rcases hy with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · have hij : i ≠ j := fun h => hxy (by rw [h])
        left
        rw [hu_inner, if_neg (fun h => hij (hposinj h)), ha2]
        ring
      · rw [huv_inner, ha2, hb2]
        by_cases hc : pos i = pos j
        · right; rw [if_pos hc]; ring
        · left; rw [if_neg hc]; ring
    · rcases hy with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · rw [real_inner_comm, huv_inner, ha2, hb2]
        by_cases hc : pos j = pos i
        · right; rw [if_pos hc]; ring
        · left; rw [if_neg hc]; ring
      · have hij : i ≠ j := fun h => hxy (by rw [h])
        left
        rw [hv_inner, if_neg (fun h => hij (hposinj h)), ha2]
        ring
