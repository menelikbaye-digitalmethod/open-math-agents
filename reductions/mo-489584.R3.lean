import OMAStatements.S_mo_489584
import Mathlib

/-!
# A shorter representation at the first nonbinary denomination

Source: JetfiRex, MathOverflow 489584. Let B be the last power of two before the first
nonbinary denomination A = B+r. At some total A+t there are two representations of equal
length, one using binary coins only and the other beginning with A. Uniqueness forces a
larger correcting coin C whose remaining binary digits strictly improve on t. The two
steps ask for bounded gaps when C is below 2B and when C reaches or exceeds 2B.

The estimate t ≤ 5B/8 is sharp for this comparison of the two prescribed lengths: for
B = 8 and A = 13 their first tie is t = 5. This need not be an admissible coin system.
Binary weight preliminaries are adapted from @masmt555, PR #133443. The inequality
C−A ≤ r is also recorded in @abjiang22's note #463690 and the original question.
-/

namespace OMA.R_mo_489584_R3
open OMA.S_mo_489584

@[simp] private theorem weight_zero : (0:ℕ).bitIndices.length = 0 := by simp
@[simp] private theorem weight_even (v : ℕ) : (2*v).bitIndices.length = v.bitIndices.length := by simp
@[simp] private theorem weight_odd (v : ℕ) : (2*v+1).bitIndices.length = v.bitIndices.length+1 := by simp

private theorem weight_succ (v : ℕ) : (v+1).bitIndices.length ≤ v.bitIndices.length+1 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rcases Nat.even_or_odd v with ⟨m,hm⟩|⟨m,hm⟩
    · rw [show v = 2*m by omega]; simp
    · have hi := ih m (by omega)
      rw [hm,show 2*m+1+1 = 2*(m+1) by ring]; simp; omega

private theorem weight_increment (v i : ℕ) : (v+2^i).bitIndices.length ≤ v.bitIndices.length+1 := by
  induction i generalizing v with
  | zero => simpa using weight_succ v
  | succ i ih =>
    rcases Nat.even_or_odd v with ⟨m,hm⟩|⟨m,hm⟩
    · rw [show v = 2*m by omega, show 2*m+2^(i+1) = 2*(m+2^i) by ring]
      simpa using ih m
    · rw [hm, show 2*m+1+2^(i+1) = 2*(m+2^i)+1 by ring]; simp; exact ih m

private theorem weight_high {v k : ℕ} (hv : v < 2^k) : (2^k+v).bitIndices.length = 1+v.bitIndices.length := by
  induction k generalizing v with
  | zero =>
    have h:v = 0 := by simpa using hv
    subst v
    decide
  | succ k ih =>
    rw [pow_succ] at hv
    rcases Nat.even_or_odd v with ⟨m,hm⟩|⟨m,hm⟩
    · rw [show v = 2*m by omega, show 2^(k+1)+2*m = 2*(2^k+m) by ring]
      simpa using ih (v:=m) (by omega)
    · rw [hm,show 2^(k+1)+(2*m+1) = 2*(2^k+m)+1 by ring]; simp; rw [ih (by omega)]; omega

private theorem binary_count (M : Multiset ℕ) (hm : ∀ v ∈ M, ∃ i : ℕ, v = 2^i) :
    M.sum.bitIndices.length ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons v M ih =>
    obtain ⟨i,rfl⟩ := hm v (by simp)
    have hi := ih (fun x h => hm x (by simp [h]))
    simpa only [Multiset.sum_cons,Multiset.card_cons,add_comm (2^i)] using
      (weight_increment M.sum i).trans (Nat.add_le_add_right hi 1)

@[simp] private theorem binary_sum (n : ℕ) : (((n.bitIndices.map (fun i => 2^i) : List ℕ) : Multiset ℕ)).sum = n := by simp
@[simp] private theorem binary_card (n : ℕ) : (((n.bitIndices.map (fun i => 2^i) : List ℕ) : Multiset ℕ)).card = n.bitIndices.length := by simp
private theorem binary_small {n c : ℕ} (h : c ∈ ((n.bitIndices.map (fun i => 2^i) : List ℕ) : Multiset ℕ)) : c ≤ n := by
  have h' : ∃ i ∈ n.bitIndices, 2^i = c := by simpa using h
  obtain ⟨i,hi,rfl⟩ := h'
  exact Nat.two_pow_le_of_mem_bitIndices hi

private theorem capped_increment (n k i : ℕ) (hik : i ≤ k) :
    ((n+2^i)/2^k + ((n+2^i)%2^k).bitIndices.length) ≤ (n/2^k + (n%2^k).bitIndices.length)+1 := by
  let B := 2^k
  have hB : 0 < B := by dsimp [B]; positivity
  have hi : 2^i ≤ B := Nat.pow_le_pow_right (by decide) hik
  have hr := Nat.mod_lt n hB
  have hd := Nat.div_add_mod n B
  have hx : n + 2^i = (n % B + 2^i) + B*(n/B) := by omega
  change (n+2^i)/B + ((n+2^i)%B).bitIndices.length ≤ n/B + (n%B).bitIndices.length+1
  rw [hx,Nat.add_mul_div_left _ _ hB,Nat.add_mul_mod_self_left]
  by_cases hl : n%B + 2^i < B
  · rw [Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl]
    have := weight_increment (n%B) i
    omega
  · have hg : n%B+2^i-B < B := by omega
    have he : n%B + 2^i = (n%B+2^i-B) + B * 1 := by omega
    have hw := weight_high (k:=k) hg
    have hinc := weight_increment (n%B) i
    change (B+(n%B+2^i-B)).bitIndices.length = _ at hw
    rw [show B+(n%B+2^i-B) = n%B + 2^i by omega] at hw
    rw [he,Nat.add_mul_div_left _ _ hB,Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt hg,Nat.mod_eq_of_lt hg]
    omega

private theorem lower_bound (k : ℕ) (M : Multiset ℕ)
    (hm : ∀ v ∈ M, ∃ i ≤ k, v = 2^i) : (M.sum/2^k + (M.sum%2^k).bitIndices.length) ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons v M ih =>
    obtain ⟨i,hi,rfl⟩ := hm v (by simp)
    have hrec := ih (fun x hx => hm x (by simp [hx]))
    have h := capped_increment M.sum k i hi
    simpa only [Multiset.sum_cons,Multiset.card_cons,add_comm (2 ^ i)] using
      h.trans (Nat.add_le_add_right hrec 1)

private theorem across_value {k u : ℕ} (hu : u < 2^k) :
    ((2*2^k+u)/2^k + ((2*2^k+u)%2^k).bitIndices.length) = 2 + u.bitIndices.length := by
  have hb : 0 < (2:ℕ)^k := by positivity
  rw [show 2*2^k+u = u+2^k*2 by ring,Nat.add_mul_div_left _ _ hb,
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]

private theorem weight_scale (e n : ℕ) : (2^e*n).bitIndices.length = n.bitIndices.length := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2^(e+1)*n = 2*(2^e*n) by ring,weight_even,ih]

/-- A uniform binary digit-sum tie. The two-thirds bound is sharp already at s = 3. -/
private theorem weight_shift (s : ℕ) (hs : 0 < s) :
    ∃ u : ℕ, 3*u ≤ 2*s ∧ (s+u).bitIndices.length = u.bitIndices.length+1 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hone : s = 1
    · subst s; exact ⟨0,by decide,by decide⟩
    have hℓ : 1 ≤ s.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    let e := s.log2-1
    let L := 2^e
    have hL : 0 < L := by dsimp [L]; positivity
    have he : s.log2 = e+1 := by dsimp [e]; omega
    have hlow := Nat.log2_self_le (n:=s) (by omega)
    have hhigh : s < 2^(s.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
    rw [he,pow_succ] at hlow
    rw [he,pow_succ,pow_succ] at hhigh
    change L*2 ≤ s at hlow
    change s < L*2*2 at hhigh
    by_cases hthree : s < 3*L
    · let r := s-2*L
      have hr : r < L := by dsimp [r]; omega
      have hsr : s = 2*L+r := by dsimp [r]; omega
      have hw := weight_high (k:=e+1) (v:=2*r) (by rw [pow_succ]; change 2*r < L*2; omega)
      refine ⟨r,by omega,?_⟩
      rw [show s+r = 2^(e+1)+2*r by rw [hsr,pow_succ]; change 2*L+r+r = L*2+2*r; omega,hw,
        weight_even]
      omega
    · let r := s-3*L
      have hr : r < L := by dsimp [r]; omega
      have hsr : s = 3*L+r := by dsimp [r]; omega
      by_cases hz : r = 0
      · have hs3 : s = 3*L := by omega
        refine ⟨2*L,by omega,?_⟩
        rw [show s+2*L = 2^e*5 by change s+2*L = L*5; omega, weight_scale,
          show 2*L = 2^e*2 by change 2*L = L*2; omega,weight_scale]
        decide
      · obtain ⟨v,hv,hw⟩ := ih r (by omega) (by omega)
        refine ⟨L+v,by omega,?_⟩
        have h1 := weight_high (k:=e) (v:=v) (by change v < L; omega)
        have h2 := weight_high (k:=e+2) (v:=r+v) (by
          rw [show 2^(e+2) = L*4 by dsimp [L]; ring]; omega)
        rw [show s+(L+v) = 2^(e+2)+(r+v) by
          rw [show 2^(e+2) = L*4 by dsimp [L]; ring]; omega,h2,hw]
        change _ = (2^e+v).bitIndices.length+1
        rw [h1]; omega

private theorem binary_members {S : Set ℕ} {k r : ℕ} (hr : r < 2^k)
    (hp : ∀ j ≤ k, 2^j ∈ S) : ∀ x ∈ ((r.bitIndices.map (fun i => 2^i) : List ℕ) : Multiset ℕ), x ∈ S := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ : ∃ j ∈ r.bitIndices, 2^j = x := by simpa using hx
  apply hp
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.two_pow_le_of_mem_bitIndices hj).trans hr.le

private theorem cap_add (k n : ℕ) : ((2^k+n)/2^k + ((2^k+n)%2^k).bitIndices.length) = 1+(n/2^k + (n%2^k).bitIndices.length) := by
  have hb : 0 < (2:ℕ)^k := by positivity
  rw [show 2^k+n = n+2^k*1 by ring,Nat.add_mul_div_left _ _ hb,
    Nat.add_mul_mod_self_left]
  omega

private theorem cap_weight {k n : ℕ} (hn : n < 2*2^k) : (n/2^k + (n%2^k).bitIndices.length) = n.bitIndices.length := by
  by_cases hl : n < 2^k
  · simp [Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl]
  let r := n-2^k
  have hr : r < 2^k := by dsimp [r]; omega
  have he : n = 2^k+r := by dsimp [r]; omega
  rw [he,cap_add,weight_high hr]
  simp [Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]

/-- At the indicated total there are two competing representations, the binary-only
one and the one beginning with the first nonbinary denomination A. -/
private theorem short_tie {k A r s : ℕ} (hA : A = 2^k+r) (hs : A+s = 2*2^k)
    (_hr0 : 0 < r) (hr : r < 2^k) :
    ∃ t : ℕ, t ≤ r ∧ 8*t ≤ 5*2^k ∧ 13*t ≤ 5*A ∧
      ((A+t)/2^k + ((A+t)%2^k).bitIndices.length) = t.bitIndices.length+1 := by
  by_cases h : 8*r ≤ 5*2^k
  · refine ⟨r,le_rfl,h,by omega,?_⟩
    rw [show A+r = 2^k+2*r by omega,cap_add,cap_weight (by omega),weight_even]
    omega
  · have hspos : 0 < s := by omega
    obtain ⟨u,hu,hw⟩ := weight_shift s hspos
    refine ⟨s+u,by omega,by omega,by omega,?_⟩
    rw [show A+(s+u) = 2*2^k+u by omega,across_value (by omega),hw]
    omega

/-- An actual repairing coin must improve strictly on the Hamming weight of the
tied offset. Uniqueness forces both prescribed representations to be longer than the global minimum. -/
private theorem repair {S : Set ℕ} {k A t : ℕ} (hs : UniqueSSR S)
    (hp : ∀ j ≤ k, 2^j ∈ S) (hpfx : ∀ x ∈ S, x < A → ∃ j ≤ k, x = 2^j)
    (hBA : 2^k < A) (ha : A ∈ S) (ht : t < 2^k)
    (tie : ((A+t)/2^k + ((A+t)%2^k).bitIndices.length) = t.bitIndices.length+1) :
    ∃ C ∈ S, A < C ∧ C ≤ A+t ∧ (A+t-C).bitIndices.length < t.bitIndices.length := by
  let B := 2^k
  let n := A+t
  have hB : 0 < B := by dsimp [B]; positivity
  let R := Multiset.replicate (n/B) B + (((n%B).bitIndices.map (fun i => 2^i) : List ℕ) : Multiset ℕ)
  let T := A ::ₘ ((t.bitIndices.map (fun i => 2^i) : List ℕ) : Multiset ℕ)
  have hR : IsRep S n R := by
    constructor
    · intro x hx
      rcases Multiset.mem_add.mp hx with h|h
      · obtain rfl := Multiset.eq_of_mem_replicate h
        exact hp k le_rfl
      · exact binary_members (Nat.mod_lt _ hB) hp x h
    · dsimp [R]
      simp only [Multiset.sum_add,Multiset.sum_replicate,binary_sum,nsmul_eq_mul]
      simpa [Nat.mul_comm] using Nat.div_add_mod n B
  have hT : IsRep S n T := by
    constructor
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact ha
      · exact binary_members ht hp x hx
    · simp [T,n]
  have hRn : R.card = t.bitIndices.length+1 := by
    simpa [R,B,n] using tie
  have hTn : T.card = t.bitIndices.length+1 := by simp [T]
  have hne : R ≠ T := by
    intro he
    have hx : A ∈ R := he ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp hx with h|h
    · have hAB := Multiset.eq_of_mem_replicate h
      exact hBA.ne (by simpa [B] using hAB.symm)
    · have h' := binary_small h
      have hlt := Nat.mod_lt n hB
      change 2^k < A at hBA; dsimp [B] at *
      omega
  obtain ⟨M,hm,hmin,hu⟩ := hs n (by dsimp [n]; omega)
  have hstrict : M.card < t.bitIndices.length+1 := by
    have hle := hmin R hR
    by_contra! hz
    have hx := hu R hR (by omega)
    have hy := hu T hT (by omega)
    exact hne (hx.trans hy.symm)
  have hex : ∃ x ∈ M,A ≤ x := by
    by_contra! hy
    have hlow := lower_bound k M (fun y hym=>hpfx y (hm.1 y hym) (hy y hym))
    rw [hm.2] at hlow
    change ((A+t)/2^k + ((A+t)%2^k).bitIndices.length) ≤ M.card at hlow
    omega
  obtain ⟨C,hC,hAC⟩ := hex
  obtain ⟨U,he⟩ := Multiset.exists_cons_of_mem hC
  have hsum := hm.2
  rw [he,Multiset.sum_cons] at hsum
  change C+U.sum = A+t at hsum
  have hsmall : U.sum ≤ t := by omega
  have hUw := binary_count U (by
    intro y hy
    have hmem := hm.1 y (he ▸ Multiset.mem_cons_of_mem hy)
    obtain ⟨V,hV⟩ := Multiset.exists_cons_of_mem hy
    have hsl := hsmall
    rw [hV,Multiset.sum_cons] at hsl
    obtain ⟨j,_,hj⟩ := hpfx y hmem (by omega)
    exact ⟨j,hj⟩)
  rw [he,Multiset.card_cons] at hstrict
  have w : (A+t-C).bitIndices.length < t.bitIndices.length := by rw [show A+t-C = U.sum by omega]; omega
  refine ⟨C,hm.1 C hC,?_,by omega,w⟩
  by_contra! hle
  have e : C = A := by omega
  rw [e, Nat.add_sub_cancel_left] at w
  omega

theorem correcting_coin {S : Set ℕ} {k A r s : ℕ} (hs : UniqueSSR S)
    (hp : ∀ j ≤ k, 2^j ∈ S) (hpfx : ∀ x ∈ S, x < A → ∃ j ≤ k, x = 2^j)
    (hA : A = 2^k+r) (hdef : A+s = 2*2^k) (hr0 : 0 < r) (hr : r < 2^k) (ha : A ∈ S) :
    ∃ t C : ℕ, C ∈ S ∧ A < C ∧ C ≤ A+t ∧ t ≤ r ∧ 8*t ≤ 5*2^k ∧ 13*t ≤ 5*A ∧
      (A+t-C).bitIndices.length < t.bitIndices.length ∧ ((A+t)/2^k + ((A+t)%2^k).bitIndices.length) = t.bitIndices.length+1 := by
  obtain ⟨t,htr,h8,h13,htie⟩ := short_tie hA hdef hr0 hr
  obtain ⟨C,hc,hlt,hle,hw⟩ := repair hs hp hpfx (by omega) ha (by omega) htie
  exact ⟨t,C,hc,hlt,hle,htr,h8,h13,hw,htie⟩
private theorem first_extra {S : Set ℕ} (hp : ∀ a ∈ S, 0 < a)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) (hu : UniqueSSR S)
    (hne : S ≠ Set.range (fun k : ℕ => 2^k)) :
    ∃ k A r : ℕ, A ∈ S ∧ A = 2^k+r ∧ 0 < r ∧ r < 2^k ∧
      (∀ j ≤ k, 2^j ∈ S) ∧ (∀ x ∈ S, x < A → ∃ j ≤ k, x = 2^j) := by
  classical
  obtain ⟨U,hU,_,_⟩ := hu 1 le_rfl
  have hU0 : U ≠ 0 := by intro he; have h := hU.2; simp [he] at h
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hU0
  have hxS := hU.1 x hx
  have hsum := hU.2
  obtain ⟨T,hT⟩ := Multiset.exists_cons_of_mem hx
  rw [hT,Multiset.sum_cons] at hsum
  have h1 : 1 ∈ S := (by have := hp x hxS; exact (by omega : x = 1) ▸ hxS)
  have step (i : ℕ) (hi : 2^i ∈ S) (hpow : ∀ b ∈ S, b ≤ 2^(i+1) → ∃ j : ℕ, b = 2^j) :
      2^(i+1) ∈ S := by
    obtain ⟨b,hb,hl,hh⟩ := hg _ hi
    have hh' : b ≤ 2^(i+1) := by rw [pow_succ]; omega
    obtain ⟨j,hj⟩ := hpow b hb hh'
    have hjl : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have hjh : j ≤ i+1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    rwa [hj,(by omega : j = i+1)] at hb
  have hex : ∃ a ∈ S, ¬ ∃ j : ℕ, a = 2^j := by
    by_contra! hall
    apply hne
    ext a
    constructor
    · intro ha
      obtain ⟨j,hj⟩ := hall a ha
      exact ⟨j,hj.symm⟩
    · rintro ⟨i,rfl⟩
      induction i with
      | zero => simpa using h1
      | succ i ih => exact step i ih (fun b hb _ => hall b hb)
  let A := Nat.find hex
  obtain ⟨ha,hnot⟩ := Nat.find_spec hex
  change A ∈ S at ha
  change ¬ ∃ j : ℕ,A = 2^j at hnot
  have hpos := hp _ ha
  let k := A.log2
  have hB : 2^k < A := lt_of_le_of_ne (Nat.log2_self_le (by omega)) (fun e=>hnot ⟨k,e.symm⟩)
  have hupper : A < 2^(k+1) := Nat.lt_log2_self
  have hbefore (b : ℕ) (hb : b ∈ S) (hl : b < A) : ∃ j : ℕ,b = 2^j := by
    by_contra h
    exact Nat.find_min hex hl ⟨hb,h⟩
  have initial (i : ℕ) (hi : i ≤ k) : 2^i ∈ S := by
    induction i with
    | zero => simpa using h1
    | succ i ih =>
      apply step i (ih (by omega))
      intro b hb hl
      have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
      exact hbefore b hb (by omega)
  refine ⟨k,A,A-2^k,ha,by omega,by omega,by rw [pow_succ] at hupper; omega,initial,?_⟩
  intro b hb hl
  obtain ⟨j,hj⟩ := hbefore b hb hl
  refine ⟨j,?_,hj⟩
  have jlt : j < k+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  omega

/-- A shortening coin strictly below the next dyadic boundary. -/
def H1 : Prop :=
  ∀ (S : Set ℕ), (∀ a ∈ S, 0 < a) → (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) → UniqueSSR S →
    ∀ k A r t C : ℕ, (∀ j ≤ k, 2^j ∈ S) →
    (∀ x ∈ S, x < A → ∃ j ≤ k, x = 2^j) → A = 2^k+r → 0 < r → r < 2^k →
    A ∈ S → C ∈ S → A < C → C ≤ A+t → t ≤ r → 8*t ≤ 5*2^k → 13*t ≤ 5*A →
    (A+t-C).bitIndices.length < t.bitIndices.length →
    (A+t)/2^k + ((A+t)%2^k).bitIndices.length = t.bitIndices.length+1 →
    C < 2*2^k → ∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a+D

/-- A shortening coin at or beyond the boundary, forcing r to be in the upper half. -/
def H2 : Prop :=
  ∀ (S : Set ℕ), (∀ a ∈ S, 0 < a) → (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) → UniqueSSR S →
    ∀ k A r t C : ℕ, (∀ j ≤ k, 2^j ∈ S) →
    (∀ x ∈ S, x < A → ∃ j ≤ k, x = 2^j) → A = 2^k+r → 0 < r → r < 2^k →
    A ∈ S → C ∈ S → A < C → C ≤ A+t → t ≤ r → 8*t ≤ 5*2^k → 13*t ≤ 5*A →
    (A+t-C).bitIndices.length < t.bitIndices.length →
    (A+t)/2^k + ((A+t)%2^k).bitIndices.length = t.bitIndices.length+1 →
    2*2^k ≤ C → 2^k ≤ 2*r → ∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a+D

theorem main : H1 → H2 → type_of% @OMA.S_mo_489584.main := by
  intro below above S pos grow gaps uni
  by_contra hne
  obtain ⟨k,A,r,ha,hA,hr,hr',hp,hpfx⟩ := first_extra pos grow uni hne
  let s := 2^k-r
  have hb : A+s = 2*2^k := by dsimp [s]; omega
  obtain ⟨t,C,hC,hAC,hupper,htr,h8,h13,hw,tie⟩ := correcting_coin uni hp hpfx hA hb hr hr' ha
  have hg : ∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a+D := by
    by_cases h : C < 2*2^k
    · exact below S pos grow uni k A r t C hp hpfx hA hr hr' ha hC hAC hupper htr h8 h13 hw tie h
    · exact above S pos grow uni k A r t C hp hpfx hA hr hr' ha hC hAC hupper htr h8 h13 hw tie
        (by omega) (by omega)
  obtain ⟨D,hD⟩ := hg
  obtain ⟨a,haS,hlarge⟩ := gaps D
  obtain ⟨b,hbS,hab,hshort⟩ := hD a haS
  exact (Nat.not_lt_of_ge hshort) (hlarge b hbS hab)

end OMA.R_mo_489584_R3
