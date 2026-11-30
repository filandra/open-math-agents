import OMAStatements.S_mo_218884

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab hcover
  have hsub : Set.Icc (-r) r ⊆ ⋃ i, Set.Icc (a i) (b i) := by
    intro x hx
    obtain ⟨i, hai, hib⟩ := hcover x 0 (by
      have hx2 : x^2 ≤ r^2 := by nlinarith [hx.1, hx.2, hr]
      simpa using hx2)
    exact Set.mem_iUnion.mpr ⟨i, hai, hib⟩
  have h1 : volume (Set.Icc (-r) r) ≤ ∑ i, volume (Set.Icc (a i) (b i)) :=
    (measure_mono hsub).trans (measure_iUnion_fintype_le volume _)
  rw [Real.volume_Icc] at h1
  simp_rw [Real.volume_Icc] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))] at h1
  have hsum : (0:ℝ) ≤ ∑ i, (b i - a i) := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hab i))
  have h3 : r - -r = 2 * r := by ring
  rw [h3] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hsum).mp h1
