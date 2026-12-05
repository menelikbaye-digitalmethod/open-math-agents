import OMAStatements.S_mo_98240

open OMA.S_mo_98240

private noncomputable def sampler (n : ℕ) (s : ℝ) : (ps : List ℝ) → Sampler ps.length
  | [] => .stop
  | p :: ps =>
    .draw n ⟨max 0 (min 1 (p / s)), le_max_left .., max_le zero_le_one (min_le_left ..)⟩
      (fun x => sampler (n-x) (s-p) ps)

private theorem scaled (p s : ℝ) (hp : 0 ≤ p) (hs : p ≤ s) (n x : ℕ) (hx : x ≤ n) :
    s ^ n * ((p / s) ^ x * (1 - p / s) ^ (n-x)) = p ^ x * (s-p) ^ (n-x) := by
  have h1 : s * (p / s) = p := by
    by_cases h : s = 0
    · have : p = 0 := by linarith
      simp [h, this]
    · field_simp
  have h2 : s * (1 - p / s) = s-p := by linarith only [h1, mul_sub s 1 (p / s), mul_one s]
  calc
    _ = (s * (p / s)) ^ x * (s * (1-p/s)) ^ (n-x) := by
      rw [mul_pow, mul_pow]
      conv_lhs => lhs; rw [show n = x + (n-x) by omega, pow_add]
      ring
    _ = _ := by rw [h1, h2]

private theorem law (p : List ℝ) (hp : ∀ w ∈ p, 0 ≤ w) (x : List ℕ)
    (hl : x.length = p.length) (n : ℕ) :
    p.sum ^ n * mass (sampler n p.sum p) x = histogramMass n (p.zip x) := by
  induction p generalizing x n with
  | nil =>
    cases x with
    | nil => cases n <;> simp [sampler, mass, histogramMass]
    | cons => simp at hl
  | cons a t ih =>
    cases x with
    | nil => simp at hl
    | cons b u =>
      have ha := hp a (by simp)
      have ht : ∀ w ∈ t, 0 ≤ w := fun w hw => hp w (by simp [hw])
      have hsum : 0 ≤ t.sum := List.sum_nonneg ht
      have hlu : u.length = t.length := by simpa using hl
      let s := a + t.sum
      have hs : a ≤ s := by dsimp [s]; linarith
      have hn : 0 ≤ s := ha.trans hs
      have hq : a / s ≤ 1 := by
        by_cases hh : s = 0
        · simp [hh]
        · exact (div_le_one (lt_of_le_of_ne hn (Ne.symm hh))).2 hs
      have hclamp : max 0 (min 1 (a / s)) = a / s := by
        rw [min_eq_right hq, max_eq_right (div_nonneg ha hn)]
      have hsub : s-a = t.sum := by dsimp [s]; ring
      change s ^ n * ((n.choose b : ℝ) * (max 0 (min 1 (a/s))) ^ b *
        (1 - max 0 (min 1 (a/s))) ^ (n-b) * mass (sampler (n-b) (s-a) t) u) =
          histogramMass n ((a,b) :: t.zip u)
      rw [hclamp, hsub]
      by_cases hb : b ≤ n
      · have hscl := scaled a s ha hs n b hb
        rw [hsub] at hscl
        calc
          _ = (n.choose b : ℝ) * a ^ b * (t.sum ^ (n-b) * mass (sampler (n-b) t.sum t) u) := by
            linear_combination (n.choose b : ℝ) * mass (sampler (n-b) t.sum t) u * hscl
          _ = _ := by
            rw [ih ht u hlu (n-b)]
            simp only [histogramMass, List.map_cons, List.sum_cons, List.prod_cons]
            by_cases he : ((t.zip u).map Prod.snd).sum = n-b
            · rw [if_pos he, if_pos (by omega)]
              have hf : (n.choose b : ℝ) * (b.factorial : ℝ) * ((n-b).factorial : ℝ) =
                  (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
              rw [← hf]
              field_simp
              <;> ring
            · rw [if_neg he, if_neg (by omega), mul_zero]
      · have hm : b + ((t.zip u).map Prod.snd).sum ≠ n := by omega
        simp [Nat.choose_eq_zero_of_lt (by omega : n < b), histogramMass, hm]

theorem OMA.solution : type_of% @OMA.S_mo_98240.main := by
  intro n p hp h
  refine ⟨sampler n p.sum p, ?_⟩
  intro x hx
  simpa only [h, one_pow, one_mul] using law p hp x hx n
