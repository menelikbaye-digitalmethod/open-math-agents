import OMAReductions.R_oeis_a136863_R1_H1_R1

/-!
For a least counterexample, every proper decimal suffix `b ≥ 10` ending in 001
must have an image that reaches beyond its own block. Otherwise the suffix and its
image would be a smaller counterexample. An exceptional suffix equal to 1 can
also be excluded when it occupies the lower half of a candidate: the separated
cross term then has leading digit 2 or 8.

The leading-prefix screen is from the accepted first reduction of this same step
by @MehrzadGolabi (PR #145718). Desk notes #598710 and #599801 give stronger
carry bounds for the suffix equal to 1.
-/

namespace OMA.R_oeis_a136863_R1_H1_R1_H3_R2

open OMA.S_oeis_a136863 OMA.R_oeis_a136863_R1

/-- The 10-prefix case after excluding candidates with isolated decimal suffixes. -/
def H1 : Prop := ∀ v j : ℕ, 10 ≤ v → v % 1000 = 1 → UsesDigits v →
    v / 10^j = 10 → (3 ≤ j → v % 10^(j/2+2) ≠ 1) →
    (∀ s : ℕ, 3 ≤ s → 10^s ≤ v → 10 ≤ v % 10^s →
      10^s ≤ 2*(7+100*(v % 10^s)) + 10*(7+100*(v % 10^s))^2) →
    ¬ UsesDigits (2*(7+100*v) + 10*(7+100*v)^2)

/-- The corresponding residual cases with leading digits 414 or 417. -/
def H2 : Prop := ∀ v j : ℕ, 10 ≤ v → v % 1000 = 1 → UsesDigits v →
    (v / 10^j = 414 ∨ v / 10^j = 417) → (3 ≤ j → v % 10^(j/2+2) ≠ 1) →
    (∀ s : ℕ, 3 ≤ s → 10^s ≤ v → 10 ≤ v % 10^s →
      10^s ≤ 2*(7+100*(v % 10^s)) + 10*(7+100*(v % 10^s))^2) →
    ¬ UsesDigits (2*(7+100*v) + 10*(7+100*v)^2)

lemma three_digits (v : ℕ) (hv : 100 ≤ v) :
    ∃ j, 100 ≤ v / 10^j ∧ v / 10^j < 1000 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases h : v < 1000
    · exact ⟨0, by simpa, by simpa⟩
    · obtain ⟨j,h₁,h₂⟩ := ih (v/10) (by omega) (by omega)
      exact ⟨j+1, by simpa [pow_succ', ← Nat.div_div_eq_div_mul] using h₁,
        by simpa [pow_succ', ← Nat.div_div_eq_div_mul] using h₂⟩

lemma square_bounds {v p a : ℕ} (hp : 0 < p) (ha : v / p = a) :
    let z := (2*(7+100*v) + 10*(7+100*v)^2) / (100000*p^2)
    a^2 ≤ z ∧ z < (a+1)^2 := by
  have lo : a*p ≤ v := (Nat.le_div_iff_mul_le hp).mp ha.ge
  have hi : v < (a+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have xlo : 1000*(a*p) < 1000*v+71 := by omega
  have xhi : 1000*v+71 < 1000*((a+1)*p) := by omega
  have sqlo := Nat.pow_lt_pow_left xlo (by decide : 2 ≠ 0)
  have sqhi := Nat.pow_lt_pow_left xhi (by decide : 2 ≠ 0)
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    nlinarith only [Nat.succ_le_of_lt sqlo]
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    nlinarith only [sqhi]

lemma screen {a z : ℕ} (ha : UsesDigits a) (hz : UsesDigits z)
    (hlen : 100 ≤ a ∧ a < 1000) (hs : a^2 ≤ z ∧ z < (a+1)^2) :
    a/10 = 10 ∨ a = 414 ∨ a = 417 := by
  have units := last_ok ha
  have tens := last_ok (div_ok ha 1)
  have hundreds := last_ok (div_ok ha 2)
  have d3 := last_ok (div_ok hz 3)
  have d4 := last_ok (div_ok hz 4)
  have d5 := last_ok (div_ok hz 5)
  norm_num at tens hundreds d3 d4 d5
  have bounds (l u : ℕ) (hl : l ≤ a) (hu : a ≤ u) :
      l*l ≤ z ∧ z < (u+1)*(u+1) := by
    rw [← pow_two, ← pow_two]
    exact ⟨Nat.le_trans (Nat.pow_le_pow_left hl 2) hs.1,
      Nat.lt_of_lt_of_le hs.2 (Nat.pow_le_pow_left (by omega) 2)⟩
  by_cases h : a/10 = 10
  · exact Or.inl h
  right
  by_contra bad
  have cases : (110 ≤ a ∧ a ≤ 117) ∨ (140 ≤ a ∧ a ≤ 147) ∨
      (170 ≤ a ∧ a ≤ 177) ∨ (400 ≤ a ∧ a ≤ 411) ∨
      (440 ≤ a ∧ a ≤ 477) ∨ (700 ≤ a ∧ a ≤ 777) := by
    clear hz ha hs d3 d4 d5 bounds
    omega
  rcases cases with h | h | h | h | h | h <;>
    have hz' := bounds _ _ h.1 h.2 <;> norm_num at hz' <;>
    clear units tens hundreds bounds ha hz hs hlen h bad <;> omega

/-- Truncating a decimal expansion can only remove digits. -/
private theorem usesDigits_mod_pow {n : ℕ} (h : UsesDigits n) (s : ℕ) :
    UsesDigits (n % 10 ^ s) := by
  let L := (Nat.digits 10 n).take s
  have hL : Nat.digitsAppend 10 L.length (Nat.ofDigits 10 L) = L :=
    (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) L.length).1
      ⟨rfl, fun _ hmem => Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hmem)⟩
  intro d hd
  rw [Nat.self_mod_pow_eq_ofDigits_take s n (by decide : 2 ≤ 10)] at hd
  apply h d
  apply List.mem_of_mem_take (i := s)
  change d ∈ L
  rw [← hL]
  exact List.mem_append_left _ hd

/-- A low block and its polynomial value inherit their allowed digits whenever
the polynomial value fits below the cut. -/
private theorem low_block_inherits {s v b : ℕ} (hs : 3 ≤ s) (hb : b = v % 10 ^ s)
    (hv : v % 1000 = 1) (hd : UsesDigits v)
    (hf : UsesDigits (2 * (7 + 100 * v) + 10 * (7 + 100 * v) ^ 2))
    (hsmall : 2 * (7 + 100 * b) + 10 * (7 + 100 * b) ^ 2 < 10 ^ s) :
    b % 1000 = 1 ∧ UsesDigits b ∧ UsesDigits (2 * (7 + 100 * b) + 10 * (7 + 100 * b) ^ 2) := by
  have hdiv : 1000 ∣ 10 ^ s := pow_dvd_pow 10 hs
  have hmod : v ≡ b [MOD 10 ^ s] := by simp [Nat.ModEq, hb]
  have hlin := (Nat.ModEq.refl 7).add ((Nat.ModEq.refl 100).mul hmod)
  have hval : (2 * (7 + 100 * v) + 10 * (7 + 100 * v) ^ 2) % 10 ^ s =
      2 * (7 + 100 * b) + 10 * (7 + 100 * b) ^ 2 := calc
    _ = _ % 10 ^ s := ((Nat.ModEq.refl 2).mul hlin).add ((Nat.ModEq.refl 10).mul (hlin.pow 2))
    _ = _ := Nat.mod_eq_of_lt hsmall
  exact ⟨by rwa [hb, Nat.mod_mod_of_dvd _ hdiv], by simpa only [hb] using usesDigits_mod_pow hd s,
    hval ▸ usesDigits_mod_pow hf s⟩

private theorem forbidden_position {x hi rem digit pos : ℕ}
    (hx : UsesDigits x) (hdecomp : x = rem + 10 ^ (pos + 1) * hi)
    (lo : digit * 10 ^ pos ≤ rem) (up : rem < (digit + 1) * 10 ^ pos)
    (hd : digit = 2 ∨ digit = 8) : False := by
  have hp : 0 < (10 : ℕ)^pos := by positivity
  have lower := (Nat.le_div_iff_mul_le hp).mpr lo
  have upper := (Nat.div_lt_iff_lt_mul hp).mpr up
  have hdiv : rem / 10^pos = digit := by omega
  have eqn : x = rem + 10^pos * (10*hi) := by rw [hdecomp, pow_succ]; ring
  have allowed := last_ok (div_ok hx pos)
  rw [eqn, Nat.add_mul_div_left _ _ hp, hdiv] at allowed
  omega

private theorem sparse_prefix {v j : ℕ} (hj : 3 ≤ j)
    (leading : v / 10^j = 10 ∨ v / 10^j = 414 ∨ v / 10^j = 417)
    (good : UsesDigits (2*(7+100*v)+10*(7+100*v)^2)) :
    v % 10^(j/2+2) ≠ 1 := by
  intro sparse
  let t := j/2+2
  let P := 10^t
  let U := v/P
  have ht : t ≤ j := by dsimp [t]; omega
  have hp : 0 < P := by dsimp [P]; positivity
  have hjp : 0 < (10:ℕ)^j := by positivity
  have hv : v = 1 + P*U := by
    change v % P = 1 at sparse
    change v = 1 + P*(v/P)
    rw [← sparse]
    exact (Nat.mod_add_div v P).symm
  have decomp : 2*(7+100*v)+10*(7+100*v)^2 =
      (214200*(P*U)+114704) + 10^(2*t+5)*U^2 := by
    rw [hv]
    dsimp [P]
    rw [show 2*t+5 = t+t+5 by omega, pow_add, pow_add]
    ring
  have position (c d : ℕ) (hexp : j+c+1 ≤ 2*t+5)
      (hlo : d*10^(j+c) ≤ 214200*(P*U)+114704)
      (hup : 214200*(P*U)+114704 < (d+1)*10^(j+c))
      (hd : d=2 ∨ d=8) : False := by
    obtain ⟨a, ha⟩ := pow_dvd_pow (10:ℕ) hexp
    exact forbidden_position (hi := a*U^2) good
      (by rw [decomp, ha]; ring) hlo hup hd
  have bounds (c : ℕ) (h : v / 10^j = c) :
      c*10^j ≤ 1 + P*U ∧ 1 + P*U < (c+1)*10^j := by
    rw [← hv]
    exact ⟨(Nat.le_div_iff_mul_le hjp).mp h.ge,
      (Nat.div_lt_iff_lt_mul hjp).mp (by omega)⟩
  have base : 1000 ≤ (10:ℕ)^j := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) hj
  rcases leading with h | h | h
  · have hb := bounds _ h
    apply position 6 2 (by dsimp [t]; omega) _ _ (Or.inl rfl) <;>
      rw [pow_add] <;> norm_num at * <;> omega
  · have hb := bounds _ h
    apply position 7 8 (by dsimp [t]; omega) _ _ (Or.inr rfl) <;>
      rw [pow_add] <;> norm_num at * <;> omega
  · have hb := bounds _ h
    apply position 7 8 (by dsimp [t]; omega) _ _ (Or.inr rfl) <;>
      rw [pow_add] <;> norm_num at * <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a136863_R1_H1_R1.H3 := by
  intro ten four v
  induction v using Nat.strong_induction_on with
  | h v smaller =>
    intro hv hmod digits
    change ¬ UsesDigits (2*(7+100*v) + 10*(7+100*v)^2)
    intro good
    have covered (s : ℕ) (hs : 3 ≤ s) (hcut : 10^s ≤ v) (hb : 10 ≤ v % 10^s) :
        10^s ≤ 2*(7+100*(v % 10^s)) + 10*(7+100*(v % 10^s))^2 := by
      by_contra! hsmall
      obtain ⟨suffix, allowed, image⟩ := low_block_inherits hs rfl hmod digits good hsmall
      have less := (Nat.mod_lt v (by positivity : 0 < (10:ℕ)^s)).trans_le hcut
      exact smaller _ less hb suffix allowed image
    obtain ⟨j, hlen⟩ := three_digits v (by omega)
    have top := div_ok good (5+j+j)
    rw [pow_add, pow_add, show (10:ℕ)^5 = 100000 by decide] at top
    rw [mul_assoc, ← pow_two] at top
    obtain h | h := screen (div_ok digits j) top hlen (square_bounds (by positivity) rfl)
    · have hp : v / 10^(j+1) = 10 := by
        simpa [pow_succ, ← Nat.div_div_eq_div_mul] using h
      exact ten v (j+1) hv hmod digits hp
        (fun hj => sparse_prefix hj (Or.inl hp) good) covered good
    · exact four v j hv hmod digits h
        (fun hj => sparse_prefix hj (Or.inr h) good) covered good

end OMA.R_oeis_a136863_R1_H1_R1_H3_R2
