import OMAStatements.S_arxiv_2207_08507

set_option maxHeartbeats 4000000 in

private lemma orbit_dvd {α : Type} [DecidableEq α] (f : α → α) (hf : Function.Injective f)
    (d : ℕ) (hd : 0 < d) :
    ∀ (S : Finset α), S.image f = S → (∀ x ∈ S, f^[d] x = x) →
      (∀ x ∈ S, ∀ i, 0 < i → i < d → f^[i] x ≠ x) → d ∣ S.card := by
  intro S
  refine Finset.strongInductionOn S
    (p := fun T => T.image f = T → (∀ x ∈ T, f^[d] x = x) →
      (∀ x ∈ T, ∀ i, 0 < i → i < d → f^[i] x ≠ x) → d ∣ T.card) ?_
  intro T ih hT hiter hfree
  by_cases hE : T = ∅
  · rw [hE]
    exact dvd_zero d
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    have hfw : ∀ y ∈ T, f y ∈ T := fun y hy => by
      have h1 : f y ∈ T.image f := Finset.mem_image_of_mem f hy
      rw [hT] at h1
      exact h1
    have hmem : ∀ i, f^[i] x₀ ∈ T := by
      intro i
      induction i with
      | zero => exact hx₀
      | succ n hn => rw [Function.iterate_succ_apply']; exact hfw _ hn
    set O := (Finset.range d).image (fun i => f^[i] x₀) with hOdef
    have hOsub : O ⊆ T := by
      intro y hy
      rw [hOdef, Finset.mem_image] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact hmem i
    have hOcard : O.card = d := by
      rw [hOdef, Finset.card_image_of_injOn]
      · exact Finset.card_range d
      · intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        rcases le_total i j with h | h
        · by_cases h0 : j - i = 0
          · omega
          · have hx' : f^[i] x₀ ∈ T := hmem i
            have hpos : 0 < j - i := Nat.pos_of_ne_zero h0
            have hlt : j - i < d := by omega
            have heq : f^[j - i] (f^[i] x₀) = f^[i] x₀ := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
              exact hij.symm
            exact absurd heq (hfree _ hx' (j - i) hpos hlt)
        · by_cases h0 : i - j = 0
          · omega
          · have hx' : f^[j] x₀ ∈ T := hmem j
            have hpos : 0 < i - j := Nat.pos_of_ne_zero h0
            have hlt : i - j < d := by omega
            have heq : f^[i - j] (f^[j] x₀) = f^[j] x₀ := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
              exact hij
            exact absurd heq (hfree _ hx' (i - j) hpos hlt)
    have hx0O : x₀ ∈ O := by
      rw [hOdef, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr hd, by simp⟩
    set T' := T \ O with hT'def
    have hT'sub : T' ⊆ T := Finset.sdiff_subset
    have hSS' : T' ⊂ T := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hT'sub, fun hEq => ?_⟩
      have hx0T' : x₀ ∈ T' := by rw [hEq]; exact hx₀
      rw [hT'def, Finset.mem_sdiff] at hx0T'
      exact hx0T'.2 hx0O
    have hT'image : T'.image f = T' := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        rw [hT'def, Finset.mem_sdiff] at hy
        rw [Finset.mem_sdiff]
        refine ⟨hfw y hy.1, ?_⟩
        intro hfyO
        rw [hOdef, Finset.mem_image] at hfyO
        obtain ⟨i, hi, hieq⟩ := hfyO
        rw [Finset.mem_range] at hi
        have hyO : y ∈ O := by
          rw [hOdef, Finset.mem_image]
          by_cases hi0 : i = 0
          · subst hi0
            rw [Function.iterate_zero_apply] at hieq
            have hd1 : f^[d] x₀ = f (f^[d - 1] x₀) := by
              conv_lhs => rw [show d = (d - 1) + 1 from by omega]
              rw [Function.iterate_succ_apply']
            have hy : y = f^[d - 1] x₀ := hf (by rw [← hieq, ← hd1, hiter x₀ hx₀])
            exact ⟨d - 1, Finset.mem_range.mpr (by omega), hy.symm⟩
          · have h1 : f^[i] x₀ = f (f^[i - 1] x₀) := by
              conv_lhs => rw [show i = (i - 1) + 1 from by omega]
              rw [Function.iterate_succ_apply']
            have hy : y = f^[i - 1] x₀ := hf (by rw [← h1, hieq])
            exact ⟨i - 1, Finset.mem_range.mpr (by omega), hy.symm⟩
        exact hy.2 hyO
      · rw [Finset.card_image_of_injective _ hf]
    have hOS : O ∩ T = O := by
      rw [Finset.inter_comm]
      exact Finset.inter_eq_right.mpr hOsub
    have hcard' : T.card = d + T'.card := by
      have hle : O.card ≤ T.card := Finset.card_le_card hOsub
      have h := Finset.card_sdiff (s := O) (t := T)
      rw [← hT'def, hOS, hOcard] at h
      omega
    have hdiv := ih T' hSS' hT'image (fun x hx => hiter x (hT'sub hx))
      (fun x hx i hi0 hi => hfree x (hT'sub hx) i hi0 hi)
    rw [hcard']
    exact dvd_add (dvd_refl d) hdiv

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08507.main := by
  intro F _ _ _ hcard a b ha0 hsq hne S hS himg
  obtain ⟨p, hCp, n, hp, hcardp⟩ := FiniteField.card' F
  rw [hcard] at hcardp
  have hp3 : p = 3 := by
    have h1 : p ∣ 27 := by
      rw [hcardp]
      have h2 : p ^ 1 ∣ p ^ (n : ℕ) := pow_dvd_pow p (by exact_mod_cast n.one_le)
      simpa using h2
    have h3 : p ∣ (3 : ℕ) := by
      have h27 : (27 : ℕ) = 3 ^ 3 := by norm_num
      rw [h27] at h1
      exact hp.dvd_of_dvd_pow h1
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp h3
  subst hp3
  haveI : CharP F 3 := hCp
  obtain ⟨s, hs⟩ := hsq
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    exact ha0 hs
  have h26 : s ^ 26 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one (K := F) s hs0
    rw [hcard] at h
    exact h
  have hpow : a ^ 13 = 1 := by
    rw [hs, mul_pow, ← pow_add]
    show s ^ 26 = 1
    exact h26
  set f : F → F := fun x => a * x + b with hfdef
  have hf : ∀ x, f x = a * x + b := fun x => rfl
  by_cases ha1 : a = 1
  · have hb0 : b ≠ 0 := by
      rcases hne with h | h
      · exact absurd ha1 h
      · exact h
    rw [ha1] at hf
    have hfinj : Function.Injective f := by
      intro x y h
      rw [hf, hf] at h
      simpa using add_right_cancel h
    have hform : ∀ n x, f^[n] x = x + (n : F) * b := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n hn =>
          intro x
          rw [Function.iterate_succ_apply', hn x, hf]
          push_cast
          ring
    have h3 : ((3 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F 3 3).mpr (dvd_refl 3)
    have hiter : ∀ x ∈ S, f^[3] x = x := by
      intro x _
      rw [hform 3 x, h3]
      simp
    have hfree : ∀ x ∈ S, ∀ i, 0 < i → i < 3 → f^[i] x ≠ x := by
      intro x _ i hi0 hi3 h
      rw [hform i x] at h
      have h2 : (i : F) * b = 0 := by linear_combination h
      have hi' : (i : F) ≠ 0 := by
        intro h
        rw [CharP.cast_eq_zero_iff F 3 i] at h
        omega
      exact mul_ne_zero hi' hb0 h2
    have hdvd := orbit_dvd f hfinj 3 (by norm_num) S himg hiter hfree
    rw [hS] at hdvd
    omega
  · have h13p : Nat.Prime 13 := by norm_num
    have hord : orderOf a = 13 := by
      have hdvd : orderOf a ∣ 13 := orderOf_dvd_of_pow_eq_one hpow
      rcases h13p.eq_one_or_self_of_dvd _ hdvd with h | h
      · rw [orderOf_eq_one_iff] at h
        exact absurd h ha1
      · exact h
    have ha_pow_ne : ∀ i, 0 < i → i < 13 → a ^ i ≠ 1 := by
      intro i hi0 hi13 h
      have hd := (orderOf_dvd_iff_pow_eq_one (x := a) (n := i)).mpr h
      rw [hord] at hd
      omega
    have hfinj : Function.Injective f := by
      intro x y h
      rw [hf, hf] at h
      exact mul_left_cancel₀ ha0 (by linear_combination h)
    have h1a : (1 : F) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have hT : ∀ i, ∑ j ∈ Finset.range i, a ^ j = (1 - a ^ i) * (1 - a)⁻¹ := by
      intro i
      have h := geom_sum_mul a i
      have h' : (∑ j ∈ Finset.range i, a ^ j) * (1 - a) = 1 - a ^ i := by
        linear_combination -h
      rw [← h', mul_assoc, mul_inv_cancel₀ h1a, mul_one]
    have hgeom : ∀ n, a * ∑ j ∈ Finset.range n, a ^ j + 1 =
        ∑ j ∈ Finset.range n, a ^ j + a ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m hm =>
          rw [Finset.sum_range_succ, pow_succ]
          linear_combination hm
    have hform : ∀ n x, f^[n] x = a ^ n * x + b * ∑ j ∈ Finset.range n, a ^ j := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n hn =>
          intro x
          rw [Function.iterate_succ_apply', hn x, hf, Finset.sum_range_succ, pow_succ]
          linear_combination b * hgeom n
    have hiter13 : ∀ x, f^[13] x = x := by
      intro x
      have hT13 : ∑ j ∈ Finset.range 13, a ^ j = 0 := by rw [hT 13, hpow]; simp
      rw [hform 13 x, hpow, hT13]
      simp
    set c := b * (1 - a)⁻¹ with hcdef
    have hneg : (a - 1) * (1 - a)⁻¹ = -1 := by
      rw [← neg_sub, neg_mul, mul_inv_cancel₀ h1a]
    have hfc : f c = c := by
      rw [hf, hcdef]
      linear_combination b * hneg
    have hci : ∀ i x, f^[i] x - x = (a ^ i - 1) * (x - c) := by
      intro i x
      rw [hform i x, hT i, hcdef]
      ring
    have hiffS : ∀ y, y ∈ S ↔ f y ∈ S := by
      intro y
      refine ⟨fun hy => ?_, fun hfy => ?_⟩
      · have h1 : f y ∈ S.image f := Finset.mem_image_of_mem f hy
        rw [himg] at h1
        exact h1
      · rw [← himg] at hfy
        obtain ⟨z, hz, hzf⟩ := Finset.mem_image.mp hfy
        have hzy : z = y := hfinj hzf
        rw [hzy] at hz
        exact hz
    set S' := S.erase c with hS'def
    have hS'image : S'.image f = S' := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        rw [hS'def, Finset.mem_erase] at hy
        rw [hS'def, Finset.mem_erase]
        refine ⟨?_, (hiffS y).mp hy.2⟩
        intro hfc2
        exact hy.1 (hfinj (by rw [hfc2, hfc]))
      · rw [Finset.card_image_of_injective _ hfinj]
    have hcard' : S'.card = 16 ∨ S'.card = 17 := by
      by_cases hcS : c ∈ S
      · left
        rw [hS'def, Finset.card_erase_of_mem hcS, hS]
      · right
        rw [hS'def, Finset.erase_eq_of_notMem hcS, hS]
    have hiter' : ∀ x ∈ S', f^[13] x = x := fun x _ => hiter13 x
    have hfree' : ∀ x ∈ S', ∀ i, 0 < i → i < 13 → f^[i] x ≠ x := by
      intro x hx i hi0 hi13 h
      rw [hS'def, Finset.mem_erase] at hx
      have h0 : (a ^ i - 1) * (x - c) = 0 := by
        rw [← hci i x, h, sub_self]
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact ha_pow_ne i hi0 hi13 (sub_eq_zero.mp h1)
      · exact hx.1 (sub_eq_zero.mp h2)
    have hdvd := orbit_dvd f hfinj 13 (by norm_num) S' hS'image hiter' hfree'
    rcases hcard' with h16 | h17
    · rw [h16] at hdvd
      omega
    · rw [h17] at hdvd
      omega
