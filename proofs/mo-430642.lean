import OMAStatements.S_mo_430642

open Set Filter MeasureTheory Real
open OMA.S_mo_430642

lemma two_mul_ofDigits_eq (d : ℕ → Fin 3) :
    ∃ a b : ℕ → Fin 3, (∀ i, a i ≠ 1) ∧ (∀ i, b i ≠ 1) ∧
      ofDigits a + ofDigits b = 2 * ofDigits d := by
  have h3 : ∀ v : Fin 3, ((if v = 0 then (0 : Fin 3) else 2 : Fin 3) : ℝ) +
      ((if v = 2 then (2 : Fin 3) else 0 : Fin 3) : ℝ) = 2 * (v : ℝ) := by
    intro v
    fin_cases v <;> simp <;> ring
  have key : ∀ i, ((if d i = 0 then (0 : Fin 3) else 2 : Fin 3) : ℝ) +
      ((if d i = 2 then (2 : Fin 3) else 0 : Fin 3) : ℝ) = 2 * ((d i : Fin 3) : ℝ) :=
    fun i => h3 (d i)
  refine ⟨fun i => if d i = 0 then (0 : Fin 3) else 2,
          fun i => if d i = 2 then (2 : Fin 3) else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases h : d i = 0
    · simp only [h, if_true]; decide
    · simp only [h, if_false]; decide
  · intro i
    by_cases h : d i = 2
    · simp only [h, if_true]; decide
    · simp only [h, if_false]; decide
  · have h1 : ∀ i, ofDigitsTerm (fun i => if d i = 0 then (0 : Fin 3) else 2) i +
        ofDigitsTerm (fun i => if d i = 2 then (2 : Fin 3) else 0) i = 2 * ofDigitsTerm d i := by
      intro i
      simp only [ofDigitsTerm]
      linear_combination key i * ((3 : ℝ) ^ (i + 1))⁻¹
    calc ofDigits (fun i => if d i = 0 then (0 : Fin 3) else 2) +
          ofDigits (fun i => if d i = 2 then (2 : Fin 3) else 0)
        = ∑' i, (ofDigitsTerm (fun i => if d i = 0 then (0 : Fin 3) else 2) i +
                 ofDigitsTerm (fun i => if d i = 2 then (2 : Fin 3) else 0) i) :=
          (summable_ofDigitsTerm.tsum_add summable_ofDigitsTerm).symm
      _ = ∑' i, 2 * ofDigitsTerm d i := tsum_congr h1
      _ = 2 * ofDigits d := summable_ofDigitsTerm.tsum_mul_left 2

lemma cantor_add_surj {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 2) :
    ∃ x ∈ cantorSet, ∃ y ∈ cantorSet, x + y = w := by
  rw [Set.mem_Icc] at hw
  have hw2 : w / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨div_nonneg hw.1 (by norm_num),
      (div_le_one (by norm_num : (0 : ℝ) < 2)).mpr hw.2⟩
  obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 3) (by norm_num : 1 < 3) hw2
  obtain ⟨a, b, ha, hb, hab⟩ := two_mul_ofDigits_eq d
  refine ⟨ofDigits a, ofDigits_zero_two_sequence_mem_cantorSet ha,
          ofDigits b, ofDigits_zero_two_sequence_mem_cantorSet hb, ?_⟩
  rw [hab, hd]
  ring

lemma one_sub_mem_cantorSet {y : ℝ} (hy : y ∈ cantorSet) : 1 - y ∈ cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  rw [cantorSet_eq_zero_two_ofDigits]
  have h02 : ∀ i, b i = 0 ∨ b i = 2 := by
    intro i
    have h1 : b i ≠ 1 := hb i
    generalize hv : b i = v
    fin_cases v
    · left; rfl
    · exact absurd hv h1
    · right; rfl
  refine ⟨fun i => 2 - b i, ?_, ?_⟩
  · intro i
    show (2 - b i : Fin 3) ≠ 1
    rcases h02 i with h | h <;> rw [h] <;> decide
  · have hcast : ∀ i, ((2 - b i : Fin 3) : ℝ) = 2 - (b i : ℝ) := by
      intro i
      rcases h02 i with h | h <;> rw [h] <;> norm_num
    have key : ∀ i, ofDigitsTerm (fun i => 2 - b i) i =
        2 * ((3 : ℝ) ^ (i + 1))⁻¹ - ofDigitsTerm b i := by
      intro i
      simp only [ofDigitsTerm, hcast i]
      ring
    have hsumm : Summable (fun i => 2 * ((3 : ℝ) ^ (i + 1))⁻¹) :=
      (summable_ofDigitsTerm (b := 3) (digits := fun _ => (2 : Fin 3))).congr (fun i => rfl)
    have hgeom : ∑' i, 2 * ((3 : ℝ) ^ (i + 1))⁻¹ = 1 :=
      Real.ofDigits_const_last_eq_one' (b := 3) (by norm_num)
    calc ofDigits (fun i => 2 - b i) = ∑' i, ofDigitsTerm (fun i => 2 - b i) i := rfl
      _ = ∑' i, (2 * ((3 : ℝ) ^ (i + 1))⁻¹ - ofDigitsTerm b i) := tsum_congr key
      _ = (∑' i, 2 * ((3 : ℝ) ^ (i + 1))⁻¹) - ∑' i, ofDigitsTerm b i :=
          hsumm.tsum_sub summable_ofDigitsTerm
      _ = 1 - ofDigits b := by rw [hgeom]; rfl

lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits]
  have hne : ∀ i : ℕ, (2 : Fin 3) ≠ 1 := fun _ => by decide
  exact ⟨fun _ => (2 : Fin 3), fun i => hne i, Real.ofDigits_const_last_eq_one' (b := 3) (by norm_num)⟩

lemma unequalDistances_cantorSet_subset : unequalDistances cantorSet ⊆ Set.Ioc (0 : ℝ) 1 := by
  intro t ht
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := ht
  have hx' := cantorSet_subset_unitInterval hx
  have hy' := cantorSet_subset_unitInterval hy
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr hxy), ?_⟩
  rw [abs_le]
  exact ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩

lemma ioo_subset_unequalDistances_cantorSet : Set.Ioo (0 : ℝ) 1 ⊆ unequalDistances cantorSet := by
  intro t ht
  rw [Set.mem_Ioo] at ht
  obtain ⟨x, hx, y, hy, hxy⟩ := cantor_add_surj (w := 1 + t)
    (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
  have hy' : 1 - y ∈ cantorSet := one_sub_mem_cantorSet hy
  refine ⟨x, hx, 1 - y, hy', ?_, ?_⟩
  · intro h
    have h1 : x + y = 1 := by linarith
    linarith [hxy, ht.1]
  · have hpos : 0 < x - (1 - y) := by linarith [hxy, ht.1]
    rw [abs_of_pos hpos]
    linarith [hxy]

lemma unequalDistances_Ioc : unequalDistances (Set.Ioc (0 : ℝ) 1) = Set.Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr hxy), ?_⟩
    rw [abs_lt]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨1, ⟨by norm_num, le_refl _⟩, 1 - t, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro h
      linarith
    · have h : 1 - (1 - t) = t := by ring
      rw [h, abs_of_pos ht0]

lemma unequalDistances_Ioo : unequalDistances (Set.Ioo (0 : ℝ) 1) = Set.Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr hxy), ?_⟩
    rw [abs_lt]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨(1 + t) / 2, ⟨by linarith, by linarith⟩, (1 - t) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro h
      linarith
    · have h : (1 + t) / 2 - (1 - t) / 2 = t := by ring
      rw [h, abs_of_pos ht0]

lemma stage_two : stage 2 = Set.Ioc (0 : ℝ) 1 := by
  have h : stage 2 = unequalDistances cantorSet := by simp [stage]
  rw [h]
  ext t
  constructor
  · intro ht
    exact unequalDistances_cantorSet_subset ht
  · intro ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact ⟨1, one_mem_cantorSet, 0, zero_mem_cantorSet, one_ne_zero, by norm_num⟩
    · exact ioo_subset_unequalDistances_cantorSet ⟨ht.1, hlt⟩

lemma stage_succ {n : ℕ} (hn : 2 ≤ n) : stage (n + 1) = unequalDistances (stage n) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  subst hk
  rfl

lemma stage_eq_Ioo : ∀ n, 3 ≤ n → stage n = Set.Ioo (0 : ℝ) 1 := by
  refine Nat.le_induction ?_ ?_
  · have h3 : stage 3 = unequalDistances (stage 2) := by simp [stage]
    rw [h3, stage_two, unequalDistances_Ioc]
  · intro m hm h_ih
    rw [stage_succ (by omega : 2 ≤ m), h_ih, unequalDistances_Ioo]

lemma limitSet_eq : limitSet = Set.Ioo (0 : ℝ) 1 := by
  ext x
  simp only [limitSet, Filter.mem_liminf_iff_eventually_mem, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    have h3 : 3 ≤ max N 3 := le_max_right _ _
    have hx := hN (max N 3) (le_max_left _ _)
    rw [stage_eq_Ioo _ h3] at hx
    exact hx
  · intro hx
    exact ⟨3, fun n hn => by rw [stage_eq_Ioo n (by omega)]; exact hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_430642.main := by
  refine ⟨?_, ?_⟩
  · rw [limitSet_eq, volume_Ioo]
    norm_num
  · refine ⟨1 / 2, ?_⟩
    rw [limitSet_eq]
    exact ⟨by norm_num, by norm_num⟩
