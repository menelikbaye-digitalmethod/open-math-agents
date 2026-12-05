import OMAStatements.S_oeis_a165242

/-!
For the twin primes 71 and 73, translation by a point of order two reduces the
first square class to 1. Tangents to auxiliary conics and congruences eliminate
the classes `-1`, `71`, and `-71` for the other two factors. Thus the group
of doubles is divisible by 2, and descent on height makes every point torsion.
-/

open OMA.S_oeis_a165242
open WeierstrassCurve WeierstrassCurve.Affine

namespace OMA.A165242

private theorem squarefreePart (n : ℕ) (hn : n ≠ 0) :
    ∃ k s : ℕ, Squarefree k ∧ n = k * s ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Squarefree n
    · exact ⟨n, 1, h, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p, hp, m, hm⟩ := h
    have hm0 : m ≠ 0 := by rintro rfl; simp_all
    have hlt : m < n := by
      rw [hm]
      have hh : 1 < p*p := by have := hp.two_le; nlinarith
      simpa using Nat.mul_lt_mul_of_pos_right hh (Nat.pos_of_ne_zero hm0)
    obtain ⟨k, s, hk, hs⟩ := ih m hlt hm0
    exact ⟨k, p * s, hk, by rw [hm, hs]; ring⟩

private theorem partDvd {a b d c : ℤ} {N : ℕ} (hN : N ≠ 0)
    (h : a * b = d * c ^ 2)
    (hbad : ∀ p : ℕ, p.Prime → p ∣ a.natAbs → p ∣ b.natAbs → p ∣ N)
    (hd : d.natAbs ∣ N) (ha : a ≠ 0) :
    ∃ k s : ℕ, k ∣ N ∧ a.natAbs = k * s ^ 2 := by
  obtain ⟨k,s,hk,hs⟩ := squarefreePart a.natAbs (by simpa)
  refine ⟨k,s,(Nat.factorization_le_iff_dvd hk.ne_zero hN).mp ?_,hs⟩
  intro p
  by_cases hp : p.Prime
  · by_cases hpk : p ∣ k
    · have hk1 := Nat.factorization_eq_one_of_squarefree hk hp hpk
      change k.factorization p ≤ N.factorization p
      rw [hk1, ← hp.dvd_iff_one_le_factorization hN]
      by_contra hpN
      have hpa : p ∣ a.natAbs := hs ▸ dvd_mul_of_dvd_left hpk _
      have hpb : ¬p ∣ b.natAbs := fun hb => hpN (hbad p hp hpa hb)
      have hpd : ¬p ∣ d.natAbs := fun hh => hpN (hh.trans hd)
      have hb0 : b.natAbs ≠ 0 := fun hb => hpb (hb ▸ dvd_zero _)
      have hd0 : d.natAbs ≠ 0 := fun hh => hpd (hh ▸ dvd_zero _)
      have hs0 : s ≠ 0 := by rintro rfl; simp_all
      have he := congrArg (fun z : ℕ => z.factorization p) (congrArg Int.natAbs h)
      simp only [Int.natAbs_mul, Int.natAbs_pow] at he
      rw [Nat.factorization_mul (by simpa) hb0,
        Nat.factorization_mul hd0 (by
          have hc : c ≠ 0 := by rintro rfl; simp_all
          simp [hc]),
        hs, Nat.factorization_mul hk.ne_zero (pow_ne_zero _ hs0)] at he
      simp [Nat.factorization_pow, hk1, Nat.factorization_eq_zero_of_not_dvd hpb,
        Nat.factorization_eq_zero_of_not_dvd hpd] at he
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpk]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem intDvd {p : ℕ} {a : ℤ} : p ∣ a.natAbs ↔ (p : ℤ) ∣ a := by
  exact Int.natCast_dvd.symm

private theorem modZero {p : ℕ} {a : ℤ} : (a : ZMod p) = 0 ↔ p ∣ a.natAbs := by
  rw [intDvd, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem modNonzero {p : ℕ} {t u : ℤ}
    (h : ¬(p ∣ t.natAbs ∧ p ∣ u.natAbs)) :
    ¬((t : ZMod p) = 0 ∧ (u : ZMod p) = 0) := by
  simpa only [modZero] using h

/-- A tangent to a conic has squarefree part supported on the primes of its coefficients. -/
private theorem tangentPart {a d A B T t u v : ℤ} {N : ℕ} (hN : N ≠ 0)
    (h : u ^ 2 - d * v ^ 2 = a * t ^ 2)
    (h₀ : A ^ 2 - d * B ^ 2 = a * T ^ 2)
    (hd : d.natAbs ∣ N)
    (hc : ∀ p : ℕ, p.Prime → p ∣ (2 * a * T ^ 2 : ℤ).natAbs → p ∣ N)
    (hprim : ∀ p : ℕ, p.Prime → ¬(p ∣ t.natAbs ∧ p ∣ u.natAbs ∧ p ∣ v.natAbs)) :
    ∃ k s : ℕ, k ∣ N ∧ (A*u - d*B*v - a*T*t).natAbs = k * s ^ 2 := by
  let L := A*u - d*B*v - a*T*t
  let M := A*u - d*B*v + a*T*t
  by_cases hL : L = 0
  · exact ⟨1,0,one_dvd _,by change L.natAbs = _; simp [hL]⟩
  have he : L * M = d * (A*v - B*u)^2 := by
    dsimp [L, M]
    linear_combination (A ^ 2 - d * B ^ 2) * h + a*t^2*h₀
  apply partDvd hN he _ hd hL
  intro p hp hpL hpM
  by_contra hpN
  let : Fact p.Prime := ⟨hp⟩
  have hd' : (d : ZMod p) ≠ 0 := fun hh => hpN ((modZero.mp hh).trans hd)
  have hc' : ((2 * a * T ^ 2 : ℤ) : ZMod p) ≠ 0 :=
    fun hh => hpN (hc p hp (modZero.mp hh))
  push_cast at hc'
  have h2 : (2 : ZMod p) ≠ 0 := by intro hh; simp [hh] at hc'
  have ha : (a : ZMod p) ≠ 0 := by intro hh; simp [hh] at hc'
  have hT : (T : ZMod p) ≠ 0 := by intro hh; simp [hh] at hc'
  have hLc : (A : ZMod p)*u - d*B*v - a*T*t = 0 := by
    simpa [L] using (modZero.mpr hpL : (L : ZMod p) = 0)
  have hMc : (A : ZMod p)*u - d*B*v + a*T*t = 0 := by
    simpa [M] using (modZero.mpr hpM : (M : ZMod p) = 0)
  have ht' : (t : ZMod p) = 0 := by
    have eq : (2 : ZMod p)*a*T*t = 0 := by linear_combination hMc - hLc
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (mul_ne_zero h2 ha) hT)
  have hS : (A : ZMod p)*u - d*B*v = 0 := by simpa [ht'] using hLc
  have he' := congrArg (Int.castRingHom (ZMod p)) he
  have hD : (A : ZMod p)*v - B*u = 0 := by
    have hz : (d : ZMod p) * ((A : ZMod p)*v - B*u)^2 = 0 := by
      simpa [L, M, hLc, hMc] using he'.symm
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp hz).resolve_left hd')
  have hdet : (A : ZMod p)^2 - d * (B : ZMod p)^2 = a * (T : ZMod p)^2 := by
    simpa using
      congrArg (Int.castRingHom (ZMod p)) h₀
  have heU : (a : ZMod p)*T^2*u = 0 := by
    linear_combination (A : ZMod p)*hS + (d : ZMod p)*B*hD - (u : ZMod p)*hdet
  have heV : (a : ZMod p)*T^2*v = 0 := by
    linear_combination (B : ZMod p)*hS + (A : ZMod p)*hD - (v : ZMod p)*hdet
  have haux := mul_ne_zero ha (pow_ne_zero 2 hT)
  exact hprim p hp ⟨modZero.mp ht',
    modZero.mp ((mul_eq_zero.mp heU).resolve_left haux),
    modZero.mp ((mul_eq_zero.mp heV).resolve_left haux)⟩

private abbrev Primitive (t u : ℤ) := ∀ p : ℕ, p.Prime → ¬(p ∣ t.natAbs ∧ p ∣ u.natAbs)

private theorem primitiveOfRat (r : ℚ) : Primitive r.den r.num := by
  intro p hp h
  exact hp.ne_one (Nat.dvd_one.mp (r.reduced ▸ Nat.dvd_gcd h.2 (by simpa using h.1)))

private theorem tangentOfPrimitive {a d A B T t u v : ℤ} {N : ℕ} (hN : N ≠ 0)
    (h : u ^ 2 - d * v ^ 2 = a * t ^ 2)
    (h₀ : A ^ 2 - d * B ^ 2 = a * T ^ 2)
    (hd : d.natAbs ∣ N)
    (hc : ∀ p : ℕ, p.Prime → p ∣ (2 * a * T ^ 2 : ℤ).natAbs → p ∣ N)
    (hprim : Primitive t u) :
    ∃ k s : ℕ, k ∣ N ∧ (A*u - d*B*v - a*T*t).natAbs = k * s ^ 2 :=
  tangentPart hN h h₀ hd hc fun p hp h' => hprim p hp ⟨h'.1,h'.2.1⟩

private theorem natAbs_of_nonneg_cast {z : ℤ} (hz : 0 ≤ z) : (z.natAbs : ℤ) = z :=
  Int.natAbs_of_nonneg hz

private theorem sqResidue {m N : ℕ} {z : ℤ} (hz : 0 ≤ z)
    (h : ∃ k s : ℕ, k ∣ N ∧ z.natAbs = k*s^2)
    (hN : ∀ k : ℕ, k ∣ N → IsSquare (k : ZMod m)) : IsSquare (z : ZMod m) := by
  obtain ⟨k,s,hk,he⟩ := h
  obtain ⟨u,hu⟩ := hN k hk
  refine ⟨u*s, ?_⟩
  have he' : z = (k : ℤ)*(s : ℤ)^2 := by
    rw [← natAbs_of_nonneg_cast hz, he]; push_cast; rfl
  rw [he']
  push_cast
  rw [hu]
  ring

private theorem sqDiv146 (k : ℕ) (hk : k ∣ 146) : IsSquare (k : ZMod 71) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp (show k ∣ 2*73 from hk)
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 73)).mp hb with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨2, by decide⟩

private theorem sqDiv142 (k : ℕ) (hk : k ∣ 142) : IsSquare (k : ZMod 73) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp (show k ∣ 2*71 from hk)
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 71)).mp hb with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨32, by decide⟩
  · exact ⟨19, by decide⟩

private theorem sqDiv2 (k : ℕ) (hk : k ∣ 2) : IsSquare (k : ZMod 73) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp hk with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨32, by decide⟩

private theorem negTangent {a d A B T t u v : ℤ} {N : ℕ} (hN : N ≠ 0)
    (h : u ^ 2 - d * v ^ 2 = a * t ^ 2)
    (h₀ : A ^ 2 - d * B ^ 2 = a * T ^ 2)
    (hd : d.natAbs ∣ N)
    (hc : ∀ p : ℕ, p.Prime → p ∣ (2 * a * T ^ 2 : ℤ).natAbs → p ∣ N)
    (hprim : Primitive t u) (hneg : d ≤ 0) (hh : 0 ≤ a*T*t) :
    0 ≤ a*T*t - (A*u - d*B*v) ∧
      ∃ k s : ℕ, k ∣ N ∧ (a*T*t - (A*u - d*B*v)).natAbs = k*s^2 := by
  constructor
  · have he : (A*u - d*B*v)^2 - (a*T*t)^2 = d * (A*v - B*u)^2 := by
      linear_combination (A^2 - d*B^2)*h + a*t^2*h₀
    have hle := mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg (A*v - B*u))
    by_contra! hlt
    nlinarith [mul_pos (show 0 < A*u - d*B*v - a*T*t by omega)
      (show 0 < A*u - d*B*v + a*T*t by omega)]
  · obtain ⟨k,s,hk,hks⟩ := tangentOfPrimitive hN h h₀ hd hc hprim
    exact ⟨k,s,hk,by rw [show a*T*t - (A*u - d*B*v) = -(A*u - d*B*v - a*T*t) by ring,
      Int.natAbs_neg, hks]⟩

private theorem sqPow71 {x : ZMod 71} (hx : IsSquare x) : x ^ 35 = 0 ∨ x ^ 35 = 1 := by
  obtain ⟨y,rfl⟩ := hx
  by_cases hy : y = 0
  · simp [hy]
  · right
    rw [← sq, ← pow_mul]
    exact @ZMod.pow_card_sub_one_eq_one 71 ⟨by decide⟩ _ hy

private theorem noMinusOne71 : ∀ x : ZMod 71, x^2 ≠ -1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- The four tangent residues cannot belong to a single square class.
private theorem localA : ∀ u v : ZMod 71, u^2 + v^2 = 2 →
    ∀ z : ZMod 71, z = 1 ∨ z = -1 →
    ¬ ((2-u-v)^35 = 0 ∨ (2-u-v)^35 = z) ∨
    ¬ ((2-u+v)^35 = 0 ∨ (2-u+v)^35 = z) ∨
    ¬ ((73-3*u-8*v)^35 = 0 ∨ (73-3*u-8*v)^35 = z) ∨
    ¬ ((73-3*u+8*v)^35 = 0 ∨ (73-3*u+8*v)^35 = z) := by
  decide +kernel

private theorem noA {t u v w : ℤ} (ht : 0 < t) (hp : Primitive t u)
    (hv : u^2 + v^2 = 2*t^2) (hw : u^2 + w^2 = 73*t^2) : False := by
  let : Fact (Nat.Prime 71) := ⟨by decide⟩
  have hM {v' : ℤ} (hh : u^2 + v'^2 = 2*t^2) :
      IsSquare ((2*t-u-v' : ℤ) : ZMod 71) := by
    have h' := negTangent (N := 146) (d := -1) (A := 1) (B := 1) (T := 1)
      (a := 2) (by decide) (by linarith) (by decide) (by decide)
      (by intro p pp h; norm_num at h; rw [show 4 = 2^2 by decide] at h
          exact (pp.dvd_of_dvd_pow h).trans (by decide)) hp (by decide) (by positivity)
    apply sqResidue _ _ sqDiv146
    · convert h'.1 using 1 <;> ring
    · convert h'.2 using 2 <;> ring
  have hN {w' : ℤ} (hh : u^2 + w'^2 = 73*t^2) :
      IsSquare ((73*t-3*u-8*w' : ℤ) : ZMod 71) := by
    have h' := negTangent (N := 146) (d := -1) (A := 3) (B := 8) (T := 1)
      (a := 73) (by decide) (by linarith) (by decide) (by decide)
      (by intro p pp h; simpa using h) hp (by decide) (by positivity)
    apply sqResidue _ _ sqDiv146
    · convert h'.1 using 1 <;> ring
    · convert h'.2 using 2 <;> ring
  let U : ZMod 71 := u
  let V : ZMod 71 := v
  let W : ZMod 71 := w
  let T : ZMod 71 := t
  have hV : U^2 + V^2 = 2*T^2 := by
    simpa [U,V,T] using congrArg (Int.castRingHom (ZMod 71)) hv
  have hW : U^2 + W^2 = 2*T^2 := by
    have h : U^2 + W^2 = 73*T^2 := by
      simpa [U,W,T] using congrArg (Int.castRingHom (ZMod 71)) hw
    rwa [show (73 : ZMod 71) = 2 by decide] at h
  have ht' : T ≠ 0 := by
    intro hh
    have eq : U^2 + V^2 = 0 := by simpa [hh] using hV
    by_cases hn : V = 0
    · have hu : U = 0 := by simpa [hn] using eq
      exact modNonzero (hp 71 (by decide)) ⟨hh,hu⟩
    · apply noMinusOne71 (U/V)
      rw [div_pow, div_eq_iff (pow_ne_zero _ hn)]
      linear_combination eq
  have hs1 : IsSquare (2*T-U-V) := by simpa [T,U,V] using hM hv
  have hs2 : IsSquare (2*T-U+V) := by simpa [T,U,V, sub_neg_eq_add] using
    (hM (v' := -v) (by simpa))
  have hs3 : IsSquare (73*T-3*U-8*V) ∧ IsSquare (73*T-3*U+8*V) := by
    have hEq : W^2 = V^2 := by linear_combination hW - hV
    have h1 : IsSquare (73*T-3*U-8*W) := by simpa [T,U,W] using hN hw
    have h2 : IsSquare (73*T-3*U+8*W) := by
      simpa [T,U,W, sub_neg_eq_add, mul_neg] using hN (w' := -w) (by simpa)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hEq with he | he
    · exact ⟨he ▸ h1, he ▸ h2⟩
    · simpa [he, sub_neg_eq_add, sub_eq_add_neg, mul_neg, and_comm] using And.intro h1 h2
  let z := T ^ 35
  have hz₂ : z^2 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one ht'
  have hz : z = 1 ∨ z = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hz₂)
  have aux (a : ZMod 71) (h : IsSquare (a*T)) : a^35 = 0 ∨ a^35 = z := by
    rcases sqPow71 h with h | h
    · left
      rw [mul_pow] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ ht')
    · right
      rw [mul_pow] at h
      apply mul_right_cancel₀ (pow_ne_zero 35 ht')
      rw [h]
      exact hz₂.symm.trans (sq z)
  have hn : (U/T)^2 + (V/T)^2 = 2 := by
    rw [div_pow, div_pow, ← add_div, hV, mul_div_cancel_right₀ _ (pow_ne_zero _ ht')]
  apply (localA _ _ hn _ hz).elim
  · exact fun hh => hh (aux _ (by convert hs1 using 1 <;> field_simp))
  · intro hh
    rcases hh with hh | hh | hh
    · exact hh (aux _ (by convert hs2 using 1 <;> field_simp))
    · exact hh (aux _ (by convert hs3.1 using 1 <;> field_simp))
    · exact hh (aux _ (by convert hs3.2 using 1 <;> field_simp))

private theorem splitPart {t u v w a d : ℤ}
    (hp : Primitive t u) (h : v^2 - w^2 = t^2) (he : u^2 - d*v^2 = a*t^2)
    (ht : t ≠ 0) :
    (∃ k s : ℕ, k ∣ 2 ∧ (v+w).natAbs = k*s^2) ∧
    (∃ k s : ℕ, k ∣ 2 ∧ (v-w).natAbs = k*s^2) := by
  have hprod : (v+w)*(v-w) = 1*t^2 := by linear_combination h
  have ha : v+w ≠ 0 := by intro h0; simp [h0] at hprod; exact (pow_ne_zero _ ht) hprod.symm
  have hb : v-w ≠ 0 := by intro h0; simp [h0] at hprod; exact (pow_ne_zero _ ht) hprod.symm
  have hbad : ∀ p : ℕ, p.Prime → p ∣ (v+w).natAbs → p ∣ (v-w).natAbs → p ∣ 2 := by
    intro p pp ha hb
    by_contra h2
    let : Fact p.Prime := ⟨pp⟩
    have h₂ : (2 : ZMod p) ≠ 0 := by
      intro hx
      exact h2 (modZero.mp (by simpa using hx : ((2 : ℤ) : ZMod p) = 0))
    have hvw : (v : ZMod p) + w = 0 := by simpa using modZero.mpr ha
    have hvw' : (v : ZMod p) - w = 0 := by simpa using modZero.mpr hb
    have hV : (v : ZMod p) = 0 :=
      (mul_eq_zero.mp (show (2 : ZMod p) * v = 0 by linear_combination hvw+hvw')).resolve_left h₂
    have hW : (w : ZMod p) = 0 := by simpa [hV] using hvw
    have hT : (t : ZMod p) = 0 := by
      have h0 : (t : ZMod p)^2 = 0 := by
        simpa [hV,hW,eq_comm] using congrArg (Int.castRingHom (ZMod p)) h
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h0
    have hU : (u : ZMod p) = 0 := by
      simpa [hV,hT] using congrArg (Int.castRingHom (ZMod p)) he
    exact hp p pp ⟨modZero.mp hT,modZero.mp hU⟩
  exact ⟨partDvd (by decide) hprod hbad (by decide) ha,
    partDvd (by decide) (by rwa [mul_comm (v-w)]) (fun p pp h1 h2 => hbad p pp h2 h1)
      (by decide) hb⟩

private def narrow16 (x : ZMod 16) : Bool := [0,1,2,4,8,9].contains x.val
private def wide16 (x : ZMod 16) : Bool := [0,1,2,4,7,8,9,12,14,15].contains x.val

private theorem residueNarrow {z : ℤ} (hz : 0 ≤ z)
    (h : ∃ k s : ℕ, k ∣ 2 ∧ z.natAbs = k*s^2) :
    narrow16 (z : ZMod 16) = true := by
  obtain ⟨k,s,hk,he⟩ := h
  have eq : z = (k : ℤ)*(s : ℤ)^2 := by rw [← Int.natAbs_of_nonneg hz,he]; push_cast; rfl
  have aux : ∀ s : ZMod 16, narrow16 (1*s^2) = true ∧ narrow16 (2*s^2) = true := by decide +kernel
  rw [eq]; push_cast
  rcases (Nat.dvd_prime Nat.prime_two).mp hk with rfl | rfl
  · exact (aux s).1
  · exact (aux s).2

private theorem residueWide {z : ℤ} (hz : 0 ≤ z)
    (h : ∃ k s : ℕ, k ∣ 2*71*73 ∧ z.natAbs = k*s^2) :
    wide16 (z : ZMod 16) = true := by
  obtain ⟨k,s,hk,he⟩ := h
  have eq : z = (k : ℤ)*(s : ℤ)^2 := by rw [← Int.natAbs_of_nonneg hz,he]; push_cast; rfl
  rw [eq]; push_cast
  obtain ⟨a,b,hab,hb,rfl⟩ := Nat.dvd_mul.mp hk
  obtain ⟨k,l,hk2,hl,rfl⟩ := Nat.dvd_mul.mp hab
  have aux : ∀ k : ZMod 16, (k = 1 ∨ k = 2) → ∀ l : ZMod 16,
      (l = 1 ∨ l = 7) → ∀ b : ZMod 16, (b = 1 ∨ b = 9) →
      ∀ s : ZMod 16, wide16 (k*l*b*s^2) = true := by decide +kernel
  push_cast
  apply aux
  · rcases (Nat.dvd_prime Nat.prime_two).mp hk2 with rfl | rfl <;> decide
  · rcases (Nat.dvd_prime (by decide : Nat.Prime 71)).mp hl with rfl | rfl <;> decide
  · rcases (Nat.dvd_prime (by decide : Nat.Prime 73)).mp hb with rfl | rfl <;> decide

private def mod2 : ZMod 16 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The two factors of v² − w² and the tangent residue are incompatible modulo 16.
private theorem localB : ∀ t u : ZMod 16, ¬(mod2 t = 0 ∧ mod2 u = 0) →
    ∀ v : ZMod 16, u^2 - 71*v^2 = 2*t^2 → ∀ w : ZMod 16, v^2 - w^2 = t^2 →
    narrow16 (v+w) = true → narrow16 (v-w) = true →
    wide16 (12*u-71*w-73*t) = false := by
  decide +kernel

private theorem noB {t u v w : ℤ} (ht : 0 < t) (hp : Primitive t u)
    (hv : u^2 - 71*v^2 = 2*t^2) (hw : u^2 - 71*w^2 = 73*t^2) : False := by
  suffices aux : ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → Primitive t u →
      u^2 - 71*v^2 = 2*t^2 → u^2 - 71*w^2 = 73*t^2 → False by
    exact aux |u| |v| (abs_nonneg _) (abs_nonneg _) (by intro p pp h; exact hp p pp ⟨h.1,by simpa only [Int.natAbs_abs] using h.2⟩)
      (by simpa only [sq_abs]) (by simpa only [sq_abs])
  clear hv hw hp
  intro u v hu hv hp e1 e2
  have he : v^2 - w^2 = t^2 := by linarith
  have hsV : 0 ≤ v + w ∧ 0 ≤ v - w := by
    constructor <;> by_contra! hn
    · nlinarith [mul_pos (show 0 < -v-w by omega) (show 0 < v-w by omega), sq_nonneg t]
    · nlinarith [mul_pos (show 0 < w-v by omega) (show 0 < v+w by omega), sq_nonneg t]
  have hs12 := splitPart hp he e1 ht.ne'
  have hp3 := tangentOfPrimitive (N := 2*71*73) (d := 71) (a := 73)
    (A := 12) (B := 1) (T := 1) (by decide) e2 (by decide) (by decide)
    (by intro p pp h; norm_num at h; exact h.trans (by decide)) hp
  have hp3pos : 0 ≤ 12*u-71*w-73*t := by
    have hs : 0 ≤ 12*u-71*w := by
      by_contra! hh
      have h1 : 0 < 71*w-12*u := by omega
      have h2 : 0 < 71*w+12*u := by omega
      nlinarith [mul_pos h1 h2, sq_nonneg w, sq_nonneg t]
    have heq : (12*u-71*w)^2 - (73*t)^2 = 71*(12*w-u)^2 := by
      linear_combination 73*e2
    by_contra! hh
    nlinarith [mul_pos (show 0 < 73*t-(12*u-71*w) by omega)
      (show 0 < 73*t+(12*u-71*w) by omega), sq_nonneg (12*w-u)]
  have h12a := residueNarrow hsV.1 hs12.1
  have h12b := residueNarrow hsV.2 hs12.2
  have h3 := residueWide hp3pos (by simpa using hp3)
  have hmod : ¬(mod2 (t : ZMod 16) = 0 ∧ mod2 (u : ZMod 16) = 0) := by
    simpa only [map_intCast] using modNonzero (hp 2 (by decide))
  have h1 : (u : ZMod 16)^2 - 71 * (v : ZMod 16)^2 = 2 * (t : ZMod 16)^2 := by
    simpa using congrArg (Int.castRingHom (ZMod 16)) e1
  have h2 : (v : ZMod 16)^2 - (w : ZMod 16)^2 = (t : ZMod 16)^2 := by
    simpa using congrArg (Int.castRingHom (ZMod 16)) he
  have hh := localB _ _ hmod _ h1 _ h2 (by simpa using h12a) (by simpa using h12b)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at h3
  rw [h3] at hh
  contradiction

private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private theorem sqPow73 {x : ZMod 73} (hx : IsSquare x) : x ^ 36 = 0 ∨ x ^ 36 = 1 := by
  obtain ⟨y,rfl⟩ := hx
  by_cases hy : y = 0
  · simp [hy]
  · right
    rw [← sq, ← pow_mul]
    exact @ZMod.pow_card_sub_one_eq_one 73 ⟨by decide⟩ _ hy

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- The squares w + v and w − v parametrize the split conic modulo 73.
private theorem localC : ∀ a b : ZMod 73, (a = 1 ∨ b = 1) →
    ∀ i j : Bool,
    let v := (a^2 - b^2)/2
    let w := (a^2 + b^2)/2
    let u := (if i then 32 else -32) * w
    let t := (if j then a*b else -(a*b))
    let l := 32*t-21*u-71*v
    let m := 32*t-21*u+71*v
    ¬ ((l^36 = 0 ∨ l^36 = 1) ∧ (m^36 = 0 ∨ m^36 = 1)) := by
  decide +kernel

private theorem noC {t u v w : ℤ} (ht : 0 < t) (hp : Primitive t u)
    (hv : u^2 + 71*v^2 = 2*t^2) (hw : u^2 + 71*w^2 = 73*t^2) : False := by
  suffices aux : ∀ w : ℤ, 0 ≤ w → u^2 + 71*w^2 = 73*t^2 → False by
    exact aux |w| (abs_nonneg _) (by simpa only [sq_abs])
  clear hw
  intro w hw he
  have hdiff : w^2-v^2=t^2 := by linarith
  have hwv : 0 ≤ w+v ∧ 0 ≤ w-v := by
    constructor <;> by_contra! hn
    · nlinarith [mul_pos (show 0 < -w-v by omega) (show 0 < w-v by omega),sq_nonneg t]
    · nlinarith [mul_pos (show 0 < v-w by omega) (show 0 < w+v by omega),sq_nonneg t]
  have hparts := splitPart (d := -71) hp hdiff (by linarith : u^2 - (-71)*w^2=73*t^2) ht.ne'
  have hplus := sqResidue hwv.1 hparts.1 sqDiv2
  have hminus := sqResidue hwv.2 hparts.2 sqDiv2
  have hL {v' : ℤ} (h' : u^2+71*v'^2=2*t^2) :
      IsSquare ((32*t-21*u-71*v' : ℤ) : ZMod 73) := by
    have hp' := negTangent (N := 142) (d := -71) (a := 2) (A := 21) (B := 1) (T := 16)
      (by decide) (by linarith) (by decide) (by decide)
      (by intro p pp h; norm_num at h; rw [show 1024 = 2^10 by decide] at h
          exact (pp.dvd_of_dvd_pow h).trans (by decide)) hp (by decide) (by positivity)
    apply sqResidue _ _ sqDiv142
    · convert hp'.1 using 1 <;> ring
    · convert hp'.2 using 2 <;> ring
  let U : ZMod 73 := u
  let V : ZMod 73 := v
  let W : ZMod 73 := w
  let T : ZMod 73 := t
  have hW : U^2 = 2*W^2 := by
    have h' : U^2+71*W^2=73*T^2 := by simpa [U,W,T] using congrArg (Int.castRingHom (ZMod 73)) he
    have hc : (73 : ZMod 73) = 0 := by decide
    have hc' : (71 : ZMod 73) = -2 := by decide
    rw [hc,hc',zero_mul] at h'
    linear_combination h'
  have hd : W^2 - V^2 = T^2 := by
    simpa [W,V,T] using congrArg (Int.castRingHom (ZMod 73)) hdiff
  have hL1 : IsSquare (32*T-21*U-71*V) := by simpa [T,U,V] using hL hv
  have hL2 : IsSquare (32*T-21*U+71*V) := by
    simpa [T,U,V,mul_neg,sub_neg_eq_add] using (hL (v' := -v) (by simpa))
  obtain ⟨a,ha⟩ : IsSquare (W+V) := by simpa [W,V] using hplus
  obtain ⟨b,hb⟩ : IsSquare (W-V) := by simpa [W,V] using hminus
  rw [← sq] at ha hb
  have h1 : W = (a^2+b^2)/2 := by
    apply (eq_div_iff (by decide : (2 : ZMod 73) ≠ 0)).mpr
    linear_combination ha+hb
  have h2 : V = (a^2-b^2)/2 := by
    apply (eq_div_iff (by decide : (2 : ZMod 73) ≠ 0)).mpr
    linear_combination ha-hb
  have h3 : ∃ j : Bool, T = if j then a*b else -(a*b) := by
    have h : T^2 = (a*b)^2 := by linear_combination -hd + hb*(W+V) + ha*b^2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have h4 : ∃ i : Bool, U = (if i then 32 else -32)*W := by
    have h : U^2 = (32*W)^2 := by
      rw [mul_pow, show (32 : ZMod 73)^2 = 2 by decide]; exact hW
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,by simpa using h⟩
  obtain ⟨i,hi⟩ := h4
  obtain ⟨j,hj⟩ := h3
  have hnorm : ∃ c : ZMod 73, c ≠ 0 ∧ (a/c = 1 ∨ b/c = 1) := by
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · have hW0 : W = 0 := by simp [h1,ha0,hb0]
        have hT0 : T = 0 := by simp [hj,ha0,hb0]
        have hU0 : U = 0 := by simp [hi,hW0]
        exact False.elim (modNonzero (hp 73 (by decide)) ⟨hT0,hU0⟩)
      · exact ⟨b,hb0,Or.inr (div_self hb0)⟩
    · exact ⟨a,ha0,Or.inl (div_self ha0)⟩
  obtain ⟨c,hc,hc'⟩ := hnorm
  apply localC (a/c) (b/c) hc' i j
  constructor <;> apply sqPow73
  · obtain ⟨z,hz⟩ := hL1
    refine ⟨z/c,?_⟩
    rw [← sq] at hz ⊢
    rw [hi,hj,h1,h2] at hz
    cases i <;> cases j <;> simp only [Bool.false_eq_true, if_false, if_true] at hz ⊢ <;>
      field_simp <;> linear_combination hz
  · obtain ⟨z,hz⟩ := hL2
    refine ⟨z/c,?_⟩
    rw [← sq] at hz ⊢
    rw [hi,hj,h1,h2] at hz
    cases i <;> cases j <;> simp only [Bool.false_eq_true, if_false, if_true] at hz ⊢ <;>
      field_simp <;> linear_combination hz

private theorem isSquareRatInt {z : ℤ} (h : IsSquare (z : ℚ)) : IsSquare z := by
  simpa using (Rat.isSquare_iff.mp h).1

private theorem xClass {x y : ℚ} (hy : y^2 = x*(x-2)*(x-73)) (hy0 : y ≠ 0) :
    ∃ k : ℕ, k ∣ 146 ∧ ∃ u : ℚ, x = k*u^2 := by
  have hxpos : 0 < x := by
    by_contra! h
    have hh : x*(x-2)*(x-73) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h (by linarith)) (by linarith)
    nlinarith [sq_pos_of_ne_zero hy0]
  let A : ℤ := x.num
  let D : ℤ := x.den
  have hd : (D : ℚ) ≠ 0 := by dsimp [D]; exact_mod_cast x.den_nz
  have hx : x = (A : ℚ)/D := (Rat.num_div_den x).symm
  have hpart : IsSquare (((A*D)*((A-2*D)*(A-73*D)) : ℤ) : ℚ) := by
    refine ⟨y*(D : ℚ)^2, ?_⟩
    rw [← sq]
    rw [hx] at hy
    push_cast
    field_simp at hy
    linear_combination -(D : ℚ)*hy
  obtain ⟨s,hs⟩ := isSquareRatInt hpart
  have hbad : ∀ p : ℕ, p.Prime → p ∣ (A*D).natAbs →
      p ∣ ((A-2*D)*(A-73*D)).natAbs → p ∣ 146 := by
    intro p hp h1 h2
    let : Fact p.Prime := ⟨hp⟩
    have h1' : (A : ZMod p)*D = 0 := by simpa using modZero.mpr h1
    have h2' : ((A : ZMod p)-2*D)*((A : ZMod p)-73*D) = 0 := by simpa using modZero.mpr h2
    have hprim := modNonzero (primitiveOfRat x p hp)
    rcases mul_eq_zero.mp h1' with hA | hD
    · have hD : (D : ZMod p) ≠ 0 := fun hz => hprim ⟨hz,hA⟩
      apply (modZero (a := 146)).mp
      rcases mul_eq_zero.mp h2' with hh | hh
      · have hz : (2 : ZMod p) = 0 := (mul_eq_zero.mp (by simpa [hA] using hh)).resolve_right hD
        simpa [show (146 : ZMod p) = 2*73 by ring, hz]
      · have hz : (73 : ZMod p) = 0 := (mul_eq_zero.mp (by simpa [hA] using hh)).resolve_right hD
        simpa [show (146 : ZMod p) = 2*73 by ring, hz]
    · exact False.elim (hprim ⟨hD,by simpa [hD] using h2'⟩)
  have hAD : 0 < A*D := mul_pos (Rat.num_pos.mpr hxpos) (by dsimp [D]; exact_mod_cast x.den_pos)
  obtain ⟨k,u,hk,hu⟩ := partDvd (d := 1) (by decide) (by simpa [sq] using hs) hbad
    (by decide) hAD.ne'
  have hu' : A*D = (k : ℤ)*(u : ℤ)^2 := by
    rw [← Int.natAbs_of_nonneg hAD.le,hu]; push_cast; rfl
  have hu'' : (A : ℚ)*D = (k : ℚ)*(u : ℚ)^2 := by exact_mod_cast hu'
  refine ⟨k,hk,(u : ℚ)/D,?_⟩
  rw [hx]
  field_simp
  exact hu''

private theorem squareDifferences {x y : ℚ} (hy : y^2 = x*(x-2)*(x-73))
    (hy0 : y ≠ 0) (hx : IsSquare x) : IsSquare (x-2) ∧ IsSquare (x-73) := by
  obtain ⟨r,hr⟩ := hx
  rw [← sq] at hr
  let u : ℤ := r.num
  let t : ℤ := r.den
  let a : ℤ := u^2-2*t^2
  let b : ℤ := u^2-73*t^2
  have ht : 0 < t := by dsimp [t]; exact_mod_cast r.den_pos
  have htQ : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hr' : r = (u : ℚ)/t := (Rat.num_div_den r).symm
  have h0 : r ≠ 0 := by intro hh; simp [hr,hh] at hy; exact hy0 (by simpa using hy)
  have hi : IsSquare ((a*b : ℤ) : ℚ) := by
    refine ⟨y*(t : ℚ)^2/r,?_⟩
    rw [← sq]
    rw [hr] at hy
    have hy' : (y/r)^2 = (r^2-2)*(r^2-73) := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ h0)]
      linear_combination hy
    rw [hr'] at hy'
    have hneq : (u : ℚ) ≠ 0 := by intro hu; exact h0 (by simp [hr',hu])
    rw [hr']
    dsimp only [a,b]
    push_cast
    field_simp at hy' ⊢
    linear_combination -hy'
  have hx2 : x-2 = (a : ℚ)/(t : ℚ)^2 := by
    rw [hr,hr']; dsimp [a]; push_cast; field_simp
  have hx73 : x-73 = (b : ℚ)/(t : ℚ)^2 := by
    rw [hr,hr']; dsimp [b]; push_cast; field_simp
  have ha0 : a ≠ 0 := by
    intro h; rw [h,Int.cast_zero,zero_div] at hx2
    rw [hx2,mul_zero,zero_mul] at hy
    exact hy0 (by simpa using hy)
  have hb0 : b ≠ 0 := by
    intro h; rw [h,Int.cast_zero,zero_div] at hx73
    rw [hx73,mul_zero] at hy
    exact hy0 (by simpa using hy)
  obtain ⟨s,hs⟩ := isSquareRatInt hi
  have hs' : a*b = s^2 := by rwa [← sq] at hs
  have hp := primitiveOfRat r
  have hbad : ∀ p : ℕ, p.Prime → p ∣ a.natAbs → p ∣ b.natAbs → p ∣ 71 := by
    intro p pp h1 h2
    let : Fact p.Prime := ⟨pp⟩
    have h1' : (u : ZMod p)^2-2*(t : ZMod p)^2 = 0 := by
      simpa [a] using (modZero.mpr h1 : (a : ZMod p) = 0)
    have h2' : (u : ZMod p)^2-73*(t : ZMod p)^2 = 0 := by
      simpa [b] using (modZero.mpr h2 : (b : ZMod p) = 0)
    have ht' : (t : ZMod p) ≠ 0 := by
      intro ht'
      have hu' : (u : ZMod p) = 0 := by simpa [ht'] using h1'
      exact modNonzero (hp p pp) ⟨ht',hu'⟩
    have eq : (71 : ZMod p)*(t : ZMod p)^2 = 0 := by linear_combination h1'-h2'
    have hz : (71 : ZMod p) = 0 := (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ ht')
    exact (modZero (a := 71)).mp (by simpa using hz)
  obtain ⟨k,v,hk,hav⟩ := partDvd (d := 1) (by decide) (by simpa using hs') hbad
    (by decide) ha0
  let d : ℤ := if a < 0 then -(k : ℤ) else k
  have ha' : a = d*(v : ℤ)^2 := by
    have h' : (a.natAbs : ℤ) = (k : ℤ)*(v : ℤ)^2 := by exact_mod_cast hav
    by_cases hn : a < 0
    · have hn' : (a.natAbs : ℤ) = -a := by
        rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
      rw [hn'] at h'
      simp [d,hn]; linarith
    · rw [Int.natAbs_of_nonneg (by omega)] at h'
      simpa [d,hn] using h'
  have hd : d ≠ 0 := fun hd => ha0 (by simp [ha',hd])
  have hv : (v : ℚ) ≠ 0 := by
    intro hh
    have hh' : (v : ℤ) = 0 := by exact_mod_cast hh
    exact ha0 (by simp [ha',hh'])
  have hdiv : d ∣ 71 := by
    have h' : (k : ℤ) ∣ (71 : ℤ) := by exact_mod_cast hk
    by_cases hn : a < 0 <;> simp [d,hn,h']
  obtain ⟨e,he⟩ : d ∣ b := by
    have hdiff : b = a - 71*t^2 := by dsimp [a,b]; ring
    rw [hdiff]
    exact dvd_sub ⟨_,ha'⟩ (dvd_mul_of_dvd_left hdiv _)
  have he' : IsSquare (e : ℚ) := by
    refine ⟨(s : ℚ)/((d : ℚ)*(v : ℚ)),?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hd) hv))]
    rw [ha',he] at hs'
    push_cast
    have h : ((d : ℚ)*(v : ℚ)^2)*((d : ℚ)*(e : ℚ)) = (s : ℚ)^2 := by exact_mod_cast hs'
    linear_combination h
  obtain ⟨w,hw⟩ := isSquareRatInt he'
  have hB : b = d*w^2 := by rw [he,hw, sq]
  have eq1 : u^2 - d*(v : ℤ)^2 = 2*t^2 := by dsimp [a] at ha'; linear_combination ha'
  have eq2 : u^2 - d*w^2 = 73*t^2 := by dsimp [b] at hB; linear_combination hB
  have hds : d = 1 ∨ d = -1 ∨ d = 71 ∨ d = -71 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 71)).mp hk with h | h <;>
      by_cases hn : a < 0 <;> simp [d,hn,h]
  rcases hds with hd1 | hd1 | hd1 | hd1
  · refine ⟨⟨(v : ℚ)/t,?_⟩,⟨(w : ℚ)/t,?_⟩⟩
    · rw [← sq,div_pow,hx2,ha',hd1]; push_cast; ring
    · rw [← sq,div_pow,hx73,hB,hd1]; push_cast; ring
  · exact (noA (v := v) (w := w) ht hp
      (by simpa [hd1,neg_mul,sub_neg_eq_add] using eq1)
      (by simpa [hd1,neg_mul,sub_neg_eq_add] using eq2)).elim
  · exact (noB ht hp (hd1 ▸ eq1) (hd1 ▸ eq2)).elim
  · exact (noC (v := v) (w := w) ht hp
      (by simpa [hd1,neg_mul,sub_neg_eq_add] using eq1)
      (by simpa [hd1,neg_mul,sub_neg_eq_add] using eq2)).elim

private abbrev C73 : WeierstrassCurve.Affine ℚ := (E 73).toAffine
private abbrev G := C73.Point

private theorem curveEq (x y : ℚ) : C73.Equation x y ↔ y^2=x*(x-2)*(x-73) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num [C73, E]
  constructor <;> intro h <;> linear_combination h

private theorem curveNS {x y : ℚ} (h : y^2=x*(x-2)*(x-73)) : C73.Nonsingular x y :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (by norm_num [C73, E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈])).1 ((curveEq x y).2 h)

private theorem affEq {x y : ℚ} (h : C73.Nonsingular x y) : y^2=x*(x-2)*(x-73) :=
  (curveEq x y).1 h.1

private theorem negY73 (x y : ℚ) : C73.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, C73, E]

private theorem addX73 (x₁ x₂ l : ℚ) : C73.addX x₁ x₂ l = l^2+75-x₁-x₂ := by
  norm_num [WeierstrassCurve.Affine.addX, C73, E]

private theorem slope73 {x y : ℚ} (hy : y ≠ 0) :
    C73.slope x x y y = (3*x^2-150*x+146)/(2*y) := by
  rw [slope_of_Y_ne rfl (by rw [negY73]; intro h; apply hy; linarith)]
  rw [negY73]
  simp [C73,E]
  ring

private def Tzero : G := .some 0 0 (curveNS (by norm_num))
private def Ttwo : G := .some 2 0 (curveNS (by norm_num))
private def Tlarge : G := .some 73 0 (curveNS (by norm_num))

private theorem twice0 {x : ℚ} (h : C73.Nonsingular x 0) : (Point.some x 0 h : G) + .some x 0 h = 0 :=
  Point.add_self_of_Y_eq (by rw [negY73,neg_zero])

private theorem sameX {x y z : ℚ} (hy : C73.Nonsingular x y) (hz : C73.Nonsingular x z) :
    (Point.some x y hy : G) = .some x z hz ∨ (Point.some x y hy : G) = -.some x z hz := by
  have he : y^2=z^2 := (affEq hy).trans (affEq hz).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl | he
  · exact Or.inl rfl
  · right
    rw [Point.neg_some]
    simp [WeierstrassCurve.Affine.negY, C73, E, he]

private theorem halve {x y : ℚ} (hp : C73.Nonsingular x y)
    (h0 : IsSquare x) (h2 : IsSquare (x-2)) (h73 : IsSquare (x-73)) :
    ∃ Q : G, Point.some x y hp = Q + Q := by
  obtain ⟨u,hu⟩ := h0
  obtain ⟨v,hv⟩ := h2
  obtain ⟨w,hw⟩ := h73
  rw [← sq] at hu hv hw
  let z := x+u*v+u*w+v*w
  let k := (u+v)*(u+w)*(v+w)
  have hz1 : z=(u+v)*(u+w) := by dsimp [z]; linear_combination hu
  have hz2 : z-2=(v+u)*(v+w) := by dsimp [z]; linear_combination hv
  have hz3 : z-73=(w+u)*(w+v) := by dsimp [z]; linear_combination hw
  have hk : k^2=z*(z-2)*(z-73) := by rw [hz2,hz3,hz1]; dsimp [k]; ring
  have hk0 : k ≠ 0 := by
    have h1 : u+v ≠ 0 := by
      intro h
      have hz : u^2=v^2 := by linear_combination (u-v)*h
      linarith
    have h2 : u+w ≠ 0 := by
      intro h
      have hz : u^2=w^2 := by linear_combination (u-w)*h
      linarith
    have h3 : v+w ≠ 0 := by
      intro h
      have hz : v^2=w^2 := by linear_combination (v-w)*h
      linarith
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  let Q : G := .some z k (curveNS hk)
  have hl : C73.slope z z k k = u+v+w := by
    rw [slope73 hk0, div_eq_iff (mul_ne_zero (by norm_num) hk0)]
    have h : 3*z^2-150*z+146 = (z-2)*(z-73)+z*(z-73)+z*(z-2) := by ring
    rw [h]
    conv_lhs => rw [hz2,hz3,hz1]
    dsimp [k]
    ring
  have hx : C73.addX z z (C73.slope z z k k) = x := by
    rw [hl,addX73]
    dsimp [z]
    linear_combination -hu-hv-hw
  have hy' : k ≠ C73.negY z k := by
    rw [negY73]
    intro h
    exact hk0 (by linarith)
  have H := Point.add_self_of_Y_ne (h₁ := curveNS hk) hy'
  change Q+Q = _ at H
  simp only [hx] at H
  rcases sameX hp _ with h | h
  · exact ⟨Q,h.trans H.symm⟩
  · refine ⟨-Q,?_⟩
    rw [h,← H,neg_add]

set_option maxHeartbeats 1000000 in
private theorem afterTranslation {x y e : ℚ} (hp : C73.Nonsingular x y)
    (he : C73.Nonsingular e 0) (hne : x ≠ e) :
    ∃ v, ∃ hv : C73.Nonsingular ((y/(x-e))^2+75-x-e) v,
      (Point.some x y hp : G) + .some e 0 he = .some _ v hv := by
  have h := Point.add_of_X_ne (h₁ := hp) (h₂ := he) hne
  have hx : C73.addX x e (C73.slope x e y 0) = (y/(x-e))^2+75-x-e := by
    rw [slope_of_X_ne hne, sub_zero, addX73]
  simp only [hx] at h
  exact ⟨_,_,h⟩

private theorem translateSquare {x y : ℚ} (hp : C73.Nonsingular x y) (hy : y ≠ 0) :
    ∃ T : G, T+T = 0 ∧ ∃ z v, ∃ hv : C73.Nonsingular z v,
      (Point.some x y hp : G) + T = .some z v hv ∧ IsSquare z := by
  have he := affEq hp
  have hx0 : x ≠ 0 := by intro h; simp [h,hy] at he
  have hx2 : x ≠ 2 := by intro h; simp [h,hy] at he
  have hx73 : x ≠ 73 := by intro h; simp [h,hy] at he
  obtain ⟨d,hd,u,hu⟩ := xClass he hy
  have hu0 : u ≠ 0 := by intro h; exact hx0 (by simp [hu,h])
  have hd' : d = 1 ∨ d = 2 ∨ d = 73 ∨ d = 146 := by
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp (show d ∣ 2*73 from hd)
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime (by decide : Nat.Prime 73)).mp hb with rfl | rfl <;> decide
  rcases hd' with rfl | rfl | rfl | rfl <;> norm_num at hu
  · exact ⟨0,by simp,x,y,hp,by simp,⟨u,by rwa [sq] at hu⟩⟩
  · obtain ⟨v,hv,hP⟩ := afterTranslation hp (e := 2) (curveNS (by norm_num)) hx2
    refine ⟨Ttwo,twice0 _,_,v,hv,hP,⟨y/(u*(x-2)),?_⟩⟩
    rw [← sq]
    have hg : (y/(x-2))^2+75-x-2 = (2*(x-73))/(x-2) := by
      field_simp
      linear_combination he
    rw [hg, div_pow,he]
    field_simp
    linear_combination -hu
  · obtain ⟨v,hv,hP⟩ := afterTranslation hp (e := 73) (curveNS (by norm_num)) hx73
    refine ⟨Tlarge,twice0 _,_,v,hv,hP,⟨y/(u*(x-73)),?_⟩⟩
    rw [← sq]
    have hg : (y/(x-73))^2+75-x-73 = (73*(x-2))/(x-73) := by
      field_simp
      linear_combination he
    rw [hg, div_pow,he]
    field_simp
    linear_combination -hu
  · obtain ⟨v,hv,hP⟩ := afterTranslation hp (e := 0) (curveNS (by norm_num)) hx0
    refine ⟨Tzero,twice0 _,_,v,hv,hP,⟨1/u,?_⟩⟩
    rw [← sq,sub_zero,sub_zero]
    field_simp
    linear_combination u^2*he - x*hu

/-- Each rational point is a double modulo a point of order at most two. -/
private theorem doubleModTorsion (P : G) : ∃ Q T : G, T+T=0 ∧ P=Q+Q+T := by
  cases P with
  | zero => exact ⟨0,0,by simp,by change (0 : G) = _; simp⟩
  | some x y hp =>
    by_cases hy : y = 0
    · subst y
      exact ⟨0,_,twice0 hp,by simp⟩
    · obtain ⟨T,hT,z,v,hv,hPT,hz⟩ := translateSquare hp hy
      have hnt : v ≠ 0 := by
        intro hn
        subst v
        have h := twice0 hv
        rw [← hPT] at h
        have h' : (Point.some x y hp : G) + .some x y hp = 0 := by
          calc
            _ = (.some x y hp + T) + (.some x y hp + T) - (T+T) := by abel
            _ = 0 := by rw [h,hT,sub_zero]
        have hy' : y ≠ C73.negY x y := by
          rw [negY73]; intro h; exact hy (by linarith)
        rw [Point.add_self_of_Y_ne hy'] at h'
        cases h'
      obtain ⟨hs2,hs73⟩ := squareDifferences (affEq hv) hnt hz
      obtain ⟨Q,hQ⟩ := halve hv hz hs2 hs73
      refine ⟨Q,T,hT,?_⟩
      rw [← hQ, ← hPT, add_assoc,hT,add_zero]

open MvPolynomial Height

private def xCoord : G → ℚ
  | .zero => 0
  | .some x _ _ => x

private noncomputable def pointHeight (P : G) : ℝ := logHeight₁ (xCoord P)

private theorem xDouble (x y : ℚ) (hp : C73.Nonsingular x y) :
    xCoord ((Point.some x y hp : G) + .some x y hp) =
      (x^2-146)^2/(4*x*(x-2)*(x-73)) := by
  have he := affEq hp
  by_cases hy : y = 0
  · subst y
    rw [twice0 hp]
    have h : 4*x*(x-2)*(x-73) = 0 := by linear_combination -4*he
    simp [h,xCoord]
  · have hy' : y ≠ C73.negY x y := by
      rw [negY73]; intro hh; exact hy (by linarith)
    rw [Point.add_self_of_Y_ne hy']
    simp only [xCoord]
    rw [addX73,slope73 hy]
    rw [show 4*x*(x-2)*(x-73)=4*y^2 by linear_combination -4*he]
    field_simp
    linear_combination (1200-32*x)*he

private abbrev XY := MvPolynomial (Fin 2) ℚ
private noncomputable def cubic (a b c d : ℚ) : XY :=
  C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 + C d * X 1 ^ 3

private theorem cubicHom (a b c d : ℚ) : (cubic a b c d).IsHomogeneous 3 := by
  have hx : (X (0 : Fin 2) : XY).IsHomogeneous 1 := isHomogeneous_X _ _
  have hy : (X (1 : Fin 2) : XY).IsHomogeneous 1 := isHomogeneous_X _ _
  unfold cubic
  exact ((((isHomogeneous_C _ a).mul (hx.pow 3)).add
    (((isHomogeneous_C _ b).mul (hx.pow 2)).mul hy)).add
    (((isHomogeneous_C _ c).mul hx).mul (hy.pow 2))).add
    ((isHomogeneous_C _ d).mul (hy.pow 3))

private noncomputable def dblPolys : Fin 2 → XY :=
  ![(X 0 ^ 2 - C 146 * X 1 ^ 2)^2,
     C 4 * X 0 * X 1 * (X 0-C 2*X 1) * (X 0-C 73*X 1)]

private noncomputable def bezoutPolys : Fin 2 × Fin 2 → XY := fun (i,j) =>
  ![![cubic 1 (21900/5041) (-63948/5041) 0,
     cubic (-5475/5041) (-26645/5041) (399675/5041) (2334102/5041)],
    ![cubic 0 (-3/107453956) (150/107453956) (5041/107453956),
     cubic (3/429815824) (75/429815824) (-730/429815824) (-21900/429815824)]] i j

private theorem bezoutHom (i : Fin 2 × Fin 2) : (bezoutPolys i).IsHomogeneous 3 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> exact cubicHom _ _ _ _

private theorem bezoutEval (z : Fin 2 → ℚ) (i : Fin 2) :
    ∑ j, (bezoutPolys (i,j)).eval z * (dblPolys j).eval z = z i ^ (3+4) := by
  fin_cases i <;> simp [Fin.sum_univ_two,bezoutPolys,dblPolys,cubic] <;> ring

/-- The duplication formula has degree four on the x-coordinate. -/
private theorem heightGrowth : ∃ K : ℝ, 0 ≤ K ∧
    ∀ P : G, 4*pointHeight P ≤ pointHeight (P+P)+K := by
  obtain ⟨H,hH⟩ := Height.logHeight_eval_ge' (N := 4) bezoutHom
  refine ⟨max (-H) 0, le_max_right _ _,?_⟩
  intro P
  cases P with
  | zero =>
    change 4*logHeight₁ (0 : ℚ) ≤ logHeight₁ (0 : ℚ) + max (-H) 0
    simpa using le_max_right (-H) (0 : ℝ)
  | some x y hp =>
    have he := hH dblPolys (x := ![x,1]) (bezoutEval _)
    have he' : (fun j => (dblPolys j).eval ![x,1]) =
        ![(x^2-146)^2,4*x*(x-2)*(x-73)] := by
      ext j; fin_cases j <;> simp [dblPolys]
    simp only [he', ← logHeight₁_div_eq_logHeight, div_one, Nat.cast_ofNat] at he
    change 4 * logHeight₁ x ≤ logHeight₁ (xCoord (_+_)) + _
    rw [xDouble]
    linarith [le_max_left (-H) 0]

private theorem finiteHeight (B : ℝ) : {P : G | pointHeight P ≤ B}.Finite := by
  apply Set.Finite.of_finite_fibers xCoord
  · apply (NumberField.finite_setOfPred_logHeight₁_le (K := ℚ) B).subset
    rintro _ ⟨P,hP,rfl⟩
    exact hP
  · intro x hx
    by_cases h : ∃ y, ∃ hp : C73.Nonsingular x y, True
    · obtain ⟨y,hp,_⟩ := h
      apply (Set.toFinite {0, Point.some x y hp, -(Point.some x y hp : G)}).subset
      intro P hP
      cases P with
      | zero => simp [show (Point.zero : G) = 0 from rfl]
      | some z w hw =>
        have he : z=x := hP.2
        subst z
        rcases sameX hw hp with hh | hh
        · simp [hh]
        · simp [hh]
    · apply (Set.toFinite ({0} : Set G)).subset
      intro P hP
      cases P with
      | zero => rfl
      | some z w hw =>
        have he : z=x := hP.2
        subst z
        exact (h ⟨w,hw,trivial⟩).elim

private theorem rank73 : rank 73 = 0 := by
  change Module.rank ℤ G = 0
  rw [Module.rank_eq_zero_iff_isTorsion]
  intro P
  obtain ⟨K,hK,hGrow⟩ := heightGrowth
  let B := max (pointHeight (P+P)) K
  have hB : ∀ n : ℕ, ∃ Q : G, (∃ S : G, Q=S+S) ∧
      pointHeight Q ≤ B ∧ (2^n : ℕ) • Q = P+P := by
    intro n
    induction n with
    | zero => exact ⟨P+P,⟨P,rfl⟩,le_max_left _ _,by simp⟩
    | succ n ih =>
      obtain ⟨Q,⟨S,rfl⟩,hS,he⟩ := ih
      obtain ⟨T,U,hU,hu⟩ := doubleModTorsion S
      have he' : (T+T)+(T+T) = S+S := by
        rw [hu]
        calc
          _ = (T+T)+(T+T)+(U+U) := by rw [hU,add_zero]
          _ = _ := by abel
      refine ⟨T+T,⟨T,rfl⟩,?_,?_⟩
      · have hg := hGrow (T+T)
        rw [he'] at hg
        have hb : K ≤ B := le_max_right _ _
        linarith
      · rw [pow_succ, mul_smul,two_nsmul, he',he]
  choose f hf using hB
  let g : ℕ → {Q : G // pointHeight Q ≤ B} := fun n => ⟨f n,(hf n).2.1⟩
  let : Finite {Q : G // pointHeight Q ≤ B} := (finiteHeight B).to_subtype
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have he' : f i = f j := congrArg Subtype.val he
  have step : ∀ i j : ℕ, i < j → f i = f j →
      ∃ n : ℕ, 0 < n ∧ n • (P+P) = 0 := by
    intro i j hlt he
    have hpow : (2^(j-i) : ℕ) • (P+P) = P+P := by
      calc
        _ = (2^(j-i) : ℕ) • ((2^i : ℕ) • f i) := by rw [(hf i).2.2]
        _ = (2^j : ℕ) • f j := by rw [smul_smul,← pow_add,Nat.sub_add_cancel hlt.le,he]
        _ = _ := (hf j).2.2
    have hpos : 1 < (2^(j-i) : ℕ) := Nat.one_lt_pow (by omega) (by decide)
    refine ⟨2^(j-i)-1,by omega,?_⟩
    apply (add_left_inj (a := P+P)).mp
    calc
      _ = ((2^(j-i)-1)+1 : ℕ) • (P+P) := by rw [add_nsmul,one_nsmul]
      _ = 0 + (P+P) := by rw [Nat.sub_add_cancel (by omega),hpow,zero_add]
  obtain ⟨n,hn,hP⟩ := (Nat.lt_or_gt_of_ne hij).elim
    (fun h => step i j h he') (fun h => step j i h he'.symm)
  have hn2 : (2*(n : ℤ)) ≠ 0 := by positivity
  refine ⟨⟨2*(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr hn2⟩,?_⟩
  change (2*(n : ℤ)) • P = 0
  rw [mul_comm,mul_smul,two_zsmul,natCast_zsmul]
  exact hP

end OMA.A165242

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a165242.main) := by
  intro h
  have h73 : rank 73 = 2 := (h 73 (by norm_num) (by norm_num)).2.2 (by decide)
  rw [OMA.A165242.rank73] at h73
  norm_num at h73
