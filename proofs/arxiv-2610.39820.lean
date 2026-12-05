import OMAStatements.S_arxiv_2610_39820

-- Credit: @ivillar

open OMA.S_arxiv_2610_39820

private lemma alg (c x0 : ℚ) (h : Function.minimalPeriod (f c) x0 = 3) :
    let u := x0 + f c x0
    u ≠ 0 ∧ u ≠ -1 ∧ x0 + f c (f c x0) = -1 / (1 + u) ∧ x0 = x0T u ∧ c = cT u := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hper, hfix⟩ := Function.minimalPeriod_eq_prime_iff.mp h
  let x1 := f c x0; let x2 := f c x1
  have h1 : x1 = x0 ^ 2 + c := rfl
  have h2 : x2 = x1 ^ 2 + c := rfl
  have h3 : x0 = x2 ^ 2 + c := by
    have hp : (f c)^[3] x0 = x0 := hper
    simpa [Function.iterate_succ_apply', x1, x2, f] using hp.symm
  have hd : x0 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hfix)
  let u := x0 + x1; let v := x0 + x2; let w := x1 + x2
  have k1 : 1 + u + u * w = 0 := (mul_eq_zero.mp (by
    dsimp [u, w]; linear_combination h3 - h2 + (1 + x1 + x2) * (h2 - h1) : (x0 - x1) * _ = 0)).resolve_left hd
  have k2 : u * w * v = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    dsimp [u, v, w]; linear_combination h1 - h3 + (x0 + x2) * (h3 - h2 + (x1 + x2) * (h2 - h1)) :
      (x0 - x1) * (_ - 1) = 0)).resolve_left hd
  have hu : u ≠ 0 := fun e => by simp [e] at k2
  have hu1 : 1 + u ≠ 0 := fun e => by
    have : u * w = 0 := by linear_combination k1 - e
    simp [this] at k2
  have hu1' : u + 1 ≠ 0 := by rwa [add_comm]
  have hv : v * (1 + u) = -1 := by linear_combination v * k1 - k2
  have hx0 : x0 = x0T u := by
    unfold x0T; rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hu) hu1')]
    dsimp [u, v, w] at hv k1 ⊢; linear_combination u * hv - (1 + u) * k1
  refine ⟨hu, fun e => hu1 (by linarith), (eq_div_iff hu1).mpr hv, hx0, ?_⟩
  have hc : c = u - x0 - x0 ^ 2 := by dsimp [u]; linear_combination -h1
  change c = cT u
  generalize (u : ℚ) = t at hu hu1' hx0 hc ⊢
  rw [hc, hx0]; unfold x0T cT; field_simp; ring

private lemma param (t : ℚ) (h0 : t ≠ 0) (h1 : t ≠ -1) :
    (f (cT t) (x0T t) = x1T t ∧ f (cT t) (x1T t) = x2T t ∧ f (cT t) (x2T t) = x0T t) ∧
    x0T t + x1T t = t ∧ x1T t ≠ x0T t := by
  have h1' : t + 1 ≠ 0 := fun e => h1 (by linarith)
  refine ⟨by unfold f cT x0T x1T x2T; refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring,
    by unfold x0T x1T; field_simp; ring, fun h => ?_⟩
  have e : x0T t - x1T t = (t ^ 2 + t + 1) / (t * (t + 1)) := by unfold x0T x1T; field_simp; ring
  rw [h, sub_self] at e
  rcases div_eq_zero_iff.mp e.symm with h2 | h2
  · nlinarith [sq_nonneg (t + 1 / 2)]
  · exact mul_ne_zero h0 h1' h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39820.main := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun c x0 h => by obtain ⟨a1, a2, a3, -, -⟩ := alg c x0 h; exact ⟨a1, a2, a3⟩,
    fun t h0 h1 => ?_, fun c x0 h => ?_⟩
  · obtain ⟨⟨e1, e2, e3⟩, _, hne⟩ := param t h0 h1
    refine ⟨Function.minimalPeriod_eq_prime ?_ (fun hf => hne (e1 ▸ hf)), e1, e2, e3⟩
    show f (cT t) (f (cT t) (f (cT t) (x0T t))) = x0T t
    rw [e1, e2, e3]
  · obtain ⟨a1, a2, -, a4, a5⟩ := alg c x0 h
    refine ⟨x0 + f c x0, ⟨a1, a2, a5, a4⟩, fun t ⟨ht0, ht1, hc, hx⟩ => ?_⟩
    obtain ⟨⟨e1, -, -⟩, hs, -⟩ := param t ht0 ht1
    rw [hc, hx, e1, hs]
