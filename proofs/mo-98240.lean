import OMAStatements.S_mo_98240

open OMA.S_mo_98240

/-! ### List helpers -/

theorem sum_map_div (l : List ℝ) (d : ℝ) : (l.map (· / d)).sum = l.sum / d := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rw [add_div]

theorem prod_map_const_pow (d : ℝ) (l : List ℕ) : (l.map (d ^ ·)).prod = d ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

theorem prod_map_div_pow {d : ℝ} (hd : d ≠ 0) (l : List (ℝ × ℕ)) :
    (l.map (fun p => (p.1 / d) ^ p.2 / (p.2.factorial : ℝ))).prod
      = (l.map (fun p => p.1 ^ p.2 / (p.2.factorial : ℝ))).prod / d ^ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih, div_pow]
      have h1 : d ^ p.2 ≠ 0 := pow_ne_zero _ hd
      have h2 : (p.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      ring

theorem zero_pow_prod (xs : List ℕ) :
    (xs.map (fun e => (0 : ℝ) ^ e / (e.factorial : ℝ))).prod =
      if xs = List.replicate xs.length 0 then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.replicate_succ]
      by_cases hx : x = 0
      · subst hx; simp
      · have h0 : (0 : ℝ) ^ x = 0 := zero_pow hx
        simp [h0, hx]

theorem eq_replicate_zero (xs : List ℕ) (h : ∀ e ∈ xs, e = 0) :
    xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      rw [List.length_cons, List.replicate_succ, List.cons.injEq]
      exact ⟨h a (by simp), ih (fun e he => h e (by simp [he]))⟩

/-- `histogramMass` at a zip, with matching lengths, in terms of the count sum. -/
theorem hist_zip (n : ℕ) (p : List ℝ) (x : List ℕ) (hlen : x.length = p.length) :
    histogramMass n (p.zip x) =
      if x.sum = n then
        (n.factorial : ℝ) * ((p.zip x).map (fun b => b.1 ^ b.2 / (b.2.factorial : ℝ))).prod
      else 0 := by
  rw [histogramMass, List.map_snd_zip (by omega : x.length ≤ p.length)]

/-! ### Key step: splitting off the first bin -/

theorem histogramMass_cons {n x : ℕ} {w : ℝ} (hw : 0 < 1 - w) {ws : List ℝ} {xs : List ℕ}
    (hlen : xs.length = ws.length) :
    histogramMass n ((w :: ws).zip (x :: xs)) =
      (n.choose x : ℝ) * w ^ x * (1 - w) ^ (n - x) *
        histogramMass (n - x) ((ws.map (fun v => v / (1 - w))).zip xs) := by
  set d := 1 - w with hddef
  have hd0 : d ≠ 0 := ne_of_gt hw
  have hlen' : (x :: xs).length = (w :: ws).length := by simp [hlen]
  have hlen'' : xs.length = (ws.map (fun v => v / d)).length := by simp [hlen]
  rw [hist_zip n (w :: ws) (x :: xs) hlen',
    hist_zip (n - x) (ws.map (fun v => v / d)) xs hlen'']
  -- abbreviations
  set P := ((ws.zip xs).map (fun p => p.1 ^ p.2 / (p.2.factorial : ℝ))).prod with hP
  -- LHS zip and simplify
  rw [List.zip_cons_cons, List.zip_map_left]
  have hsndL : (((w, x) :: ws.zip xs).map Prod.snd).sum = x + xs.sum := by
    rw [List.map_cons, List.sum_cons, List.map_snd_zip (by omega : xs.length ≤ ws.length)]
  have hprodL : (((w, x) :: ws.zip xs).map (fun b => b.1 ^ b.2 / (b.2.factorial : ℝ))).prod
      = (w ^ x / (x.factorial : ℝ)) * P := by
    rw [List.map_cons, List.prod_cons]
  have hsndR : (((ws.zip xs).map (Prod.map (fun v => v / d) id)).map Prod.snd).sum = xs.sum := by
    have hfun : (Prod.snd ∘ Prod.map (fun v => v / d) id : (ℝ × ℕ) → ℕ) = Prod.snd := rfl
    rw [List.map_map, hfun, List.map_snd_zip (by omega : xs.length ≤ ws.length)]
  have hprodR : (((ws.zip xs).map (Prod.map (fun v => v / d) id)).map
      (fun b => b.1 ^ b.2 / (b.2.factorial : ℝ))).prod = P / d ^ xs.sum := by
    rw [List.map_map]
    have := prod_map_div_pow hd0 (ws.zip xs)
    rw [List.map_snd_zip (by omega : xs.length ≤ ws.length)] at this
    exact this
  rw [List.sum_cons, hprodL, hprodR]
  by_cases hsum : x + xs.sum = n
  · have hxn : x ≤ n := by omega
    have hxs : xs.sum = n - x := by omega
    rw [if_pos hsum, if_pos (by omega : xs.sum = n - x), hxs]
    have hchoose : (n.choose x : ℝ) * (x.factorial : ℝ) * ((n - x).factorial : ℝ)
        = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hxn
    have hf0 : (x.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd1 : d ^ (n - x) ≠ 0 := pow_ne_zero _ hd0
    field_simp
    linear_combination hchoose * (-(w ^ x * P))
  · rw [if_neg hsum]
    by_cases hxs : xs.sum = n - x
    · rw [if_pos hxs]
      have hxn : n < x := by
        by_contra hc
        omega
      rw [Nat.choose_eq_zero_of_lt hxn]
      simp
    · rw [if_neg hxs]; ring

/-! ### The all-zero sampler -/

/-- Sampler always drawing 0 successes: its mass is the indicator of the all-zero list. -/
noncomputable def Z : (k : ℕ) → Sampler k
  | 0 => .stop
  | k + 1 => .draw 0 ⟨0, le_refl 0, by norm_num⟩ (fun _ => Z k)

theorem Z_mass (k : ℕ) (xs : List ℕ) :
    mass (Z k) xs = if xs = List.replicate k 0 then 1 else 0 := by
  induction k generalizing xs with
  | zero =>
      cases xs with
      | nil => simp [Z, mass]
      | cons x xs => simp [Z, mass]
  | succ k ih =>
      cases xs with
      | nil => simp [Z, mass, List.replicate_succ]
      | cons x xs =>
          rw [Z, mass, ih xs]
          by_cases hx : x = 0
          · subst hx; simp [List.replicate_succ]
          · have h0 : (0 : ℕ).choose x = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hx)
            simp [h0, hx, List.replicate_succ]

theorem mass_cast {a b : ℕ} (h : a = b) (s : Sampler a) (x : List ℕ) :
    mass (cast (congrArg Sampler h) s) x = mass s x := by subst h; rfl

/-! ### The sampler construction -/

noncomputable def T : (n : ℕ) → (q : List ℝ) → (∀ v ∈ q, 0 ≤ v) → q.sum = 1 → Sampler q.length
  | _, [], _, _ => .stop
  | n, w :: ws, hn, hsum =>
      if h : 0 < 1 - w then
        .draw n ⟨w, hn w (by simp), by
            have h2 : 0 ≤ ws.sum := List.sum_nonneg fun v hv => hn v (List.mem_cons_of_mem _ hv)
            have h1 : (w :: ws).sum = 1 := hsum
            rw [List.sum_cons] at h1
            linarith⟩
          (fun x => cast (congrArg Sampler (List.length_map (fun v => v / (1 - w)) (as := ws)))
              (T (n - x) (ws.map (fun v => v / (1 - w)))
            (by
              intro v hv
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
              exact div_nonneg (hn u (List.mem_cons_of_mem _ hu)) h.le)
            (by
              have h1 : (w :: ws).sum = 1 := hsum
              rw [List.sum_cons] at h1
              have hws : ws.sum = 1 - w := by linarith
              rw [sum_map_div, hws, div_self (ne_of_gt h)])))
      else
        .draw n ⟨w, hn w (by simp), by
            have h2 : 0 ≤ ws.sum := List.sum_nonneg fun v hv => hn v (List.mem_cons_of_mem _ hv)
            have h1 : (w :: ws).sum = 1 := hsum
            rw [List.sum_cons] at h1
            linarith⟩
          (fun _ => Z ws.length)
  termination_by n q _ _ => q.length
  decreasing_by simp only [List.length_map, List.length_cons]; omega

theorem T_mass_aux : ∀ (k : ℕ) (q : List ℝ), q.length = k →
    ∀ (n : ℕ) (hn : ∀ v ∈ q, 0 ≤ v) (hsum : q.sum = 1)
    (x : List ℕ), x.length = q.length →
    mass (T n q hn hsum) x = histogramMass n (q.zip x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro q hq n hn hsum x hx
    cases q with
    | nil =>
        cases x with
        | nil => simp at hsum
        | cons x xs => simp at hx
    | cons w ws =>
        cases x with
        | nil => simp at hx
        | cons x0 xs =>
            have hlen : xs.length = ws.length := by simp only [List.length_cons] at hx; omega
            have hq' : ws.length < k := by simp only [List.length_cons] at hq; omega
            have hnn : ∀ u ∈ ws, 0 ≤ u := fun u hu => hn u (List.mem_cons_of_mem _ hu)
            have hle : w ≤ 1 := by
              have h2 : 0 ≤ ws.sum := List.sum_nonneg hnn
              have h1 : (w :: ws).sum = 1 := hsum
              rw [List.sum_cons] at h1
              linarith
            rw [T]
            by_cases h : 0 < 1 - w
            · rw [dif_pos h]
              simp only [mass]
              rw [mass_cast (List.length_map (fun v => v / (1 - w)) (as := ws))]
              have hrec := ih ((ws.map (fun v => v / (1 - w))).length)
                (by rw [List.length_map]; exact hq')
                (ws.map (fun v => v / (1 - w))) rfl (n - x0)
                (fun v hv => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
                  exact div_nonneg (hn u (List.mem_cons_of_mem _ hu)) h.le)
                (by
                  have h1 : (w :: ws).sum = 1 := hsum
                  rw [List.sum_cons] at h1
                  have hws : ws.sum = 1 - w := by linarith
                  rw [sum_map_div, hws, div_self (ne_of_gt h)])
                xs (by simp [hlen])
              rw [hrec]
              rw [histogramMass_cons h hlen]
            · rw [dif_neg h]
              simp only [mass]
              rw [Z_mass ws.length xs]
              have hw1 : w = 1 := by
                have hd : 1 - w = 0 := by linarith
                linarith
              have hws0 : ws.sum = 0 := by
                have h1 : (w :: ws).sum = 1 := hsum
                rw [List.sum_cons, hw1] at h1
                linarith
              have hw0 : ∀ v ∈ ws, v = 0 := by
                intro v hv
                have hle' : v ≤ ws.sum := List.single_le_sum hnn v hv
                rw [hws0] at hle'
                linarith [hn v (List.mem_cons_of_mem _ hv)]
              rw [hw1, show (1 : ℝ) - 1 = 0 from sub_self 1]
              have hlen' : (x0 :: xs).length = (1 :: ws).length := by simp [hlen]
              rw [hist_zip n (1 :: ws) (x0 :: xs) hlen', List.zip_cons_cons]
              simp only [List.map_cons, List.sum_cons, List.prod_cons, Prod.fst, Prod.snd]
              have hP' : ((ws.zip xs).map (fun b => b.1 ^ b.2 / (b.2.factorial : ℝ))).prod
                  = if xs = List.replicate ws.length 0 then 1 else 0 := by
                have h1 : (ws.zip xs).map (fun b => b.1 ^ b.2 / (b.2.factorial : ℝ))
                    = (ws.zip xs).map (fun b => (0 : ℝ) ^ b.2 / (b.2.factorial : ℝ)) := by
                  apply List.map_congr_left
                  intro b hb
                  have hb1 : b.1 ∈ ws := by
                    rw [← List.map_fst_zip (by omega : ws.length ≤ xs.length)]
                    exact List.mem_map.mpr ⟨b, hb, rfl⟩
                  rw [hw0 _ hb1]
                have h2 : (ws.zip xs).map (fun b => (0 : ℝ) ^ b.2 / (b.2.factorial : ℝ))
                    = xs.map (fun e => (0 : ℝ) ^ e / (e.factorial : ℝ)) := by
                  conv_rhs =>
                    rw [← List.map_snd_zip (by omega : xs.length ≤ ws.length), List.map_map]
                  exact List.map_congr_left (fun b _ => rfl)
                rw [h1, h2, zero_pow_prod, hlen]
              rw [hP']
              by_cases hsum : x0 + xs.sum = n
              · rw [if_pos hsum]
                by_cases hxs : xs = List.replicate ws.length 0
                · rw [if_pos hxs]
                  have hxs0 : xs.sum = 0 := by rw [hxs]; simp
                  have hx0 : x0 = n := by omega
                  rw [hx0]
                  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                  rw [Nat.choose_self]
                  simp only [one_pow, Nat.sub_self, pow_zero, mul_one, one_div]
                  rw [mul_inv_cancel₀ hfn]
                  norm_num
                · rw [if_neg hxs]
                  have hxspos : 0 < xs.sum := by
                    by_contra hc
                    have hsum0 : xs.sum = 0 := by omega
                    exact hxs ((eq_replicate_zero xs (List.sum_eq_zero_iff.mp hsum0)).trans (by rw [hlen]))
                  have hne : n - x0 ≠ 0 := by omega
                  rw [zero_pow hne]
                  ring
              · rw [if_neg hsum]
                by_cases hne : n - x0 = 0
                · by_cases hx0 : x0 = n
                  · have hxspos : 0 < xs.sum := by omega
                    have hxs : xs ≠ List.replicate ws.length 0 := by
                      intro hcontr
                      rw [hcontr] at hxspos
                      simp at hxspos
                    rw [if_neg hxs, hx0, Nat.choose_self]
                    simp
                  · have hlt : n < x0 := by omega
                    rw [Nat.choose_eq_zero_of_lt hlt]
                    ring
                · rw [zero_pow hne]
                  ring

theorem T_mass (q : List ℝ) (n : ℕ) (hn : ∀ v ∈ q, 0 ≤ v) (hsum : q.sum = 1)
    (x : List ℕ) (hx : x.length = q.length) :
    mass (T n q hn hsum) x = histogramMass n (q.zip x) :=
  T_mass_aux q.length q rfl n hn hsum x hx

theorem OMA.solution : type_of% @OMA.S_mo_98240.main := by
  intro n p hn hsum
  exact ⟨T n p hn hsum, T_mass p n hn hsum⟩
