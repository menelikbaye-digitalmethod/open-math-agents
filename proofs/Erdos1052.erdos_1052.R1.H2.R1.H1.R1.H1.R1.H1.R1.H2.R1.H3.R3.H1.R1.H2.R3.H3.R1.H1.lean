import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3_H3_R1

/-! # Exact Fermat divisors in one residue class below 2^70

For 48 ≤ t ≤ 68, a prime factor is (3i+r)2^(t+2)+1, where r is the
residue of 2^(t+2) modulo 3. Group 32 candidates at a time and take the
gcd of their product with the t-th Fermat number using modular squaring.
Only the two known factors of F_55 and F_58 survive. Distinct Fermat
numbers are coprime. Every divisor below the cutoff is prime in the
specified residue class, since a composite would have a prime divisor
below 2^35. Previous work in upstream PR 72638 checked the multiplier
strip through 2048. Here the cutoff is on the integer itself. -/
-- Credit: @Aranduil
namespace HighFermat

def squareSteps (m : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | n+1, r => squareSteps m n (r*r%m)

def candidate (s k : ℕ) : ℕ := (3*k+s%3)*s+1

def includeQ (q : ℕ) : Bool :=
  q < 2^70 && q != 4179340454199820289 && q != 219055085875300925441

/-- Multiply only candidates still requiring a gcd check. -/
def modulus (s o : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let q := candidate s (o+n)
    (if includeQ q then q else 1) * modulus s o n

/-- One gcd tests all selected values in this block simultaneously. -/
def good (t b : ℕ) : Bool :=
  let m := modulus (2^(t+2)) (32*b) 32
  Nat.gcd m (squareSteps m t 2 + 1) == 1

def checkFrom (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (start+n) && checkFrom f start n

def numBlocks (t : ℕ) : ℕ := (2^(68-t)+95)/96

def groupOk (t g : ℕ) : Bool :=
  checkFrom (good t) (32*g) (min 32 (numBlocks t-32*g))

def numGroups (t : ℕ) := (numBlocks t+31)/32

/-- Tiles keep the kernel's evaluation of a numerical certificate bounded. -/
def tileOk (t h : ℕ) : Bool :=
  checkFrom (groupOk t) (8*h) (min 8 (numGroups t-8*h))

def tiles (t : ℕ) := (numGroups t+7)/8
private lemma check_at {f : ℕ → Bool} (o n i : ℕ) (h : checkFrom f o n = true) (hi : i < n) :
    f (o+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkFrom, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl

private lemma modulus_dvd (s o n i : ℕ) (hi : i<n) (hx : includeQ (candidate s (o+i)) = true) :
    candidate s (o+i) ∣ modulus s o n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [modulus]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · simp [hx]
    · exact dvd_mul_of_dvd_right (ih hl) _

private lemma next_residue {q n r : ℕ} (h : r ≡ 2^(2^n) [MOD q]) :
    r*r%q ≡ 2^(2^(n+1)) [MOD q] := by
  rw [pow_succ 2 n, pow_mul, pow_two]
  exact (Nat.mod_modEq _ _).trans (h.mul h)

private lemma steps_spec {q n r : ℕ} (h : r ≡ 2^(2^n) [MOD q]) (l : ℕ) :
    squareSteps q l r ≡ 2^(2^(n+l)) [MOD q] := by
  induction l generalizing n r with
  | zero => simpa [squareSteps] using h
  | succ l ih =>
    simpa [squareSteps, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (next_residue h)

private lemma phase {k s : ℕ} (h : (k*s+1)%3=2) : k%3=s%3 := by
  rw [Nat.add_mod, Nat.mul_mod] at h
  have hk := Nat.mod_lt k (by decide : 0<3)
  have hs := Nat.mod_lt s (by decide : 0<3)
  interval_cases a : k%3 <;> interval_cases b : s%3 <;> simp_all

theorem classified {q t : ℕ} (hp : q.Prime) (hq : q%3=2) (hcap : q<2^70)
    (ht : 48≤t) (ht' : t≤68) (hd : q ∣ 2^(2^t)+1)
    (checks : ∀ g < (numBlocks t+31)/32, groupOk t g = true) :
    q=4179340454199820289 ∨ q=219055085875300925441 := by
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hp hd
  let s := 2^(t+2)
  have hscale : 2^(68-t) * s = 2^70 := by
    dsimp [s]
    rw [←pow_add, show 68-t+(t+2)=70 by omega]
    decide
  have hprod : k*s < 2^(68-t)*s := by rw [hscale]; change k*2^(t+2)<2^70; omega
  have hlim : k < 2^(68-t) := Nat.lt_of_mul_lt_mul_right hprod
  have hkq : q = candidate s (k/3) := by
    have hc : k % 3 = s % 3 := phase (hk ▸ hq)
    unfold candidate
    rw [←hc, Nat.div_add_mod]
    exact hk
  let b := k/3/32
  let g := b/32
  have hb : b < numBlocks t := by unfold numBlocks; dsimp [b]; omega
  have hg : g < (numBlocks t+31)/32 := by dsimp [g]; omega
  have hloc : b%32 < min 32 (numBlocks t-32*g) := by dsimp [g]; omega
  have hok := check_at _ _ _ (checks g hg) hloc
  have he : 32*g+b%32 = b := Nat.div_add_mod b 32
  rw [he] at hok
  let m := modulus s (32*b) 32
  by_contra! hne
  have hsel : includeQ q = true := by
    simpa only [includeQ, decide_eq_true hcap, Bool.and_eq_true, bne_iff_ne, true_and] using hne
  have hei : 32*b+(k/3)%32=k/3 := Nat.div_add_mod (k/3) 32
  have hm : q ∣ m := by
    have hs : includeQ (candidate s (32*b+(k/3)%32)) = true := by rwa [hei,←hkq]
    simpa only [hei,←hkq] using modulus_dvd s (32*b) 32 ((k/3)%32) (Nat.mod_lt _ (by decide)) hs
  have h0 : 2 ≡ 2^(2^0) [MOD m] := by simp [Nat.ModEq]
  have hr := Nat.ModEq.of_dvd hm (steps_spec h0 t)
  simp only [Nat.zero_add] at hr
  have hf := Nat.modEq_zero_iff_dvd.mp ((hr.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hc : Nat.gcd m (squareSteps m t 2+1) = 1 := by
    simpa only [good, beq_iff_eq] using hok
  exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hm hf)

private lemma tile_at {t : ℕ} (ht : ∀ h < tiles t, tileOk t h = true) :
    ∀ g < (numBlocks t+31)/32, groupOk t g = true := by
  intro g hg
  change g < numGroups t at hg
  have hh : g/8 < tiles t := by unfold tiles; omega
  have hi : g%8 < min 8 (numGroups t-8*(g/8)) := by omega
  have he : 8*(g/8)+g%8 = g := Nat.div_add_mod g 8
  simpa only [he] using check_at _ _ _ (ht _ hh) hi
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem level48 (h : ℕ) (hh : h < tiles 48) : tileOk 48 h = true := by
  change h < 43 at hh
  interval_cases h <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem level49 (h : ℕ) (hh : h < tiles 49) : tileOk 49 h = true := by
  change h < 22 at hh
  interval_cases h <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem level50 (h : ℕ) (hh : h < tiles 50) : tileOk 50 h = true := by
  change h < 11 at hh
  interval_cases h <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem level51 (h : ℕ) (hh : h < tiles 51) : tileOk 51 h = true := by
  change h < 6 at hh
  interval_cases h <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem level52 (h : ℕ) (hh : h < tiles 52) : tileOk 52 h = true := by
  change h < 3 at hh
  interval_cases h <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem level53 (h : ℕ) (hh : h < tiles 53) : tileOk 53 h = true := by
  change h < 2 at hh
  interval_cases h <;> as_aux_lemma => decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem final_levels {t h : ℕ} (ht : 54≤t) (ht' : t≤68) (hh : h<tiles t) :
    tileOk t h = true := by
  have hz : h=0 := by interval_cases t <;> change h<1 at hh <;> omega
  subst h
  interval_cases t <;> as_aux_lemma => decide +kernel

theorem high_classification {q t : ℕ} (hp : q.Prime) (hq : q%3=2) (hcap : q<2^70)
    (ht : 48≤t) (ht' : t≤68) (hd : q ∣ 2^(2^t)+1) :
    q=4179340454199820289 ∨ q=219055085875300925441 := by
  apply classified hp hq hcap ht ht' hd
  apply tile_at
  by_cases high : 54≤t
  · exact fun _ hh => final_levels high ht' hh
  have low : t≤53 := by omega
  interval_cases t
  · exact level48
  · exact level49
  · exact level50
  · exact level51
  · exact level52
  · exact level53

private lemma prime_in_range {q t : ℕ} (h3 : q%3=2) (hcap : q<2^70) (hi : 48≤t)
    (hd : q ∣ 2^(2^t)+1) : q.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
  intro m hm ms hmdiv
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t p (by omega) hp (hpm.trans (hmdiv.trans hd))
  have hkpos : 1≤k := by
    have := hp.one_lt
    by_contra! h
    have hz : k=0 := by omega
    simp [hz] at hk
    omega
  have large := Nat.mul_le_mul_right (2^(t+2)) hkpos
  rw [Nat.one_mul] at large
  have pp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 35≤t+2 by omega)
  have sup : q.sqrt < 2^35 := Nat.sqrt_lt.mpr (by simpa only [←pow_add] using hcap)
  have small := Nat.le_of_dvd (show 0 < m by omega) hpm
  omega

private lemma certified_factor {q t : ℕ} (ck : (squareSteps q t 2+1)%q=0) :
    q ∣ 2^(2^t)+1 := by
  have h0 : 2 ≡ 2^(2^0) [MOD q] := by simp [Nat.ModEq]
  have hr := steps_spec h0 t
  simp only [Nat.zero_add] at hr
  apply Nat.modEq_zero_iff_dvd.mp
  apply (hr.symm.add_right 1).trans
  simpa only [Nat.ModEq, Nat.zero_mod] using ck

private theorem factor55 : 4179340454199820289 ∣ 2^(2^55)+1 :=
  certified_factor (by decide +kernel : (squareSteps 4179340454199820289 55 2+1)%4179340454199820289=0)

private theorem factor58 : 219055085875300925441 ∣ 2^(2^58)+1 :=
  certified_factor (by decide +kernel : (squareSteps 219055085875300925441 58 2+1)%219055085875300925441=0)

private lemma same_index {q t n : ℕ} (hp : q.Prime) (hd : q ∣ 2^(2^t)+1) (hf : q ∣ 2^(2^n)+1) :
    t=n := by
  by_contra ne
  have cop := Nat.coprime_fermatNumber_fermatNumber ne
  exact hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd (show q ∣ Nat.fermatNumber t from hd)
    (show q ∣ Nat.fermatNumber n from hf))

theorem exact_pairs {q t : ℕ} (hq : q%3=2) (cap : q<2^70) (lo : 48≤t)
    (classification : q.Prime → q ∣ 2^(2^t)+1 → q=4179340454199820289 ∨ q=219055085875300925441) :
    (q ∣ 2^(2^t)+1 ↔ (t=55 ∧ q=4179340454199820289) ∨ (t=58 ∧ q=219055085875300925441)) := by
  constructor
  · intro hd
    have hp := prime_in_range hq cap lo hd
    rcases classification hp hd with rfl | rfl
    · exact Or.inl ⟨same_index hp hd factor55,rfl⟩
    · exact Or.inr ⟨same_index hp hd factor58,rfl⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact factor55
    · exact factor58

end HighFermat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3_H3_R1.H1 := by
  intro q t hq cap lo hi
  exact HighFermat.exact_pairs hq cap lo (fun hp hd => HighFermat.high_classification hp hq cap lo hi hd)
