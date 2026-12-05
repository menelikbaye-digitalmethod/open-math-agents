import OMAReductions.R_oeis_a083396_R1
import Mathlib

namespace OMA_oeis_a083396_R1_H1

open OMA.S_oeis_a083396

private def noDivFrom (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.blt n (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else noDivFrom n (d + 1) fuel

private def isPrimeB (n : Nat) : Bool :=
  Nat.ble 2 n && Nat.blt n 1024 && noDivFrom n 2 32

private lemma noDivFrom_spec (n d fuel : Nat) (h : noDivFrom n d fuel = true)
    (hfuel : n < (d + fuel) * (d + fuel)) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro k hk hkk
    simp only [Nat.add_zero] at hfuel
    have : d * d ≤ k * k := Nat.mul_le_mul hk hk
    omega
  | succ f ih =>
    unfold noDivFrom at h
    by_cases hlt : n < d * d
    · intro k hk hkk
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · have hltb : Nat.blt n (d * d) = false := by
        cases hb : Nat.blt n (d * d) with
        | false => rfl
        | true => exact absurd (Nat.blt_eq.mp hb) hlt
      simp only [hltb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · have hmb : Nat.beq (n % d) 0 = true := Nat.beq_eq.mpr hmod
        simp [hmb] at h
      · have hmb : Nat.beq (n % d) 0 = false := by
          cases hb : Nat.beq (n % d) 0 with
          | false => rfl
          | true => exact absurd (Nat.beq_eq.mp hb) hmod
        simp only [hmb, Bool.false_eq_true, ↓reduceIte] at h
        intro k hk hkk
        rcases eq_or_lt_of_le hk with rfl | hlt'
        · intro hdvd
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hfuel) k (by omega) hkk

private lemma isPrimeB_sound {n : Nat} (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h2, hlt⟩, hnd⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨h2, ?_⟩
  intro m hm1 hmn hdvd
  by_cases hsq : m * m ≤ n
  · exact noDivFrom_spec n 2 32 hnd (by omega) m hm1 hsq hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hk2 : 2 ≤ k := by nlinarith
    have hksq : k * k ≤ m * k := by nlinarith
    exact noDivFrom_spec (m * k) 2 32 hnd (by omega) k hk2 hksq (dvd_mul_left k m)

private def digLenB (n : Nat) : Nat :=
  if Nat.blt n 10 then 1 else if Nat.blt n 100 then 2 else 3

private lemma digits_len_eq (n : Nat) (h1 : 1 ≤ n) (h2 : n < 1000) :
    (Nat.digits 10 n).length = digLenB n := by
  unfold digLenB
  by_cases h10 : n < 10
  · have hb : Nat.blt n 10 = true := Nat.blt_eq.mpr h10
    simp only [hb, ↓reduceIte]
    rw [Nat.digits_of_lt 10 n (by omega) h10]
    rfl
  · have hb : Nat.blt n 10 = false := by
      cases hc : Nat.blt n 10 with
      | false => rfl
      | true => exact absurd (Nat.blt_eq.mp hc) h10
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases h100 : n < 100
    · have hb2 : Nat.blt n 100 = true := Nat.blt_eq.mpr h100
      simp only [hb2, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega), List.length_cons,
        Nat.digits_of_lt 10 (n / 10) (by omega) (by omega)]
      rfl
    · have hb2 : Nat.blt n 100 = false := by
        cases hc : Nat.blt n 100 with
        | false => rfl
        | true => exact absurd (Nat.blt_eq.mp hc) h100
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega), List.length_cons,
        Nat.digits_def' (by omega) (by omega), List.length_cons,
        Nat.digits_of_lt 10 (n / 10 / 10) (by omega) (by omega)]
      rfl

private def witsPacked : Nat := 45845404869350360928717241860367648483486258656749549610391439822164190385858321103275396901804981251385880165404870283187714153915208380409793684013494518339011913235422364047434722672122085700226700411285705855461181784968554354026364630066631703418840926399412003539501286586678917292921763212447709096629575678850342591500727360228293258545740716922407599722434844307318135322480270165169762232376174379858967905828910901135265906510773873824216952391869842258835433646455958801506872695879573169584460183473824527030582819384557073202685320016047753578944290046411874873755107806240701726052450729140749279547416834427196412612602664292680592406581940293917581016050498885994645300467250580548923656505991725908198988590419399097358850509862533933637453758892961099983156017997941028444261434950246185782712051883545086515543315519861249007616141825987104077281219994650888483618009849363512611337432027907086542378420497083602341879935607986194348909794209940381887204874975832068628760560427301952125506588720736116740956494583013177286792073632404449745164297291201191895255455363523800642167135398681360301653384637540950241183718282292441940271323872184091215554101847177188961387321926405159555017999102312796144872503150033387339840779239151267375841628881245038699830629329417120224946938469858553988331806004268247491833282828341005604755276645572548248680733350160361230453247532665851674704318748965129003642403533021620533960674064882908355479763918498344349771604682750919754267863316274540371764172416490833681107108814361205895280986286272900174543044307734133229803472677811665113971652544690877464572937466617085997904014697191102191134611290918007776884561702380804942223649862350146667126644756587251049021666878104942553114501828030661314607887731474016505465358192281020176271362

private def getP1 (idx : Nat) : Nat := (witsPacked >>> (40 * idx)) &&& 1023
private def getQ1 (idx : Nat) : Nat := (witsPacked >>> (40 * idx + 10)) &&& 1023
private def getP2 (idx : Nat) : Nat := (witsPacked >>> (40 * idx + 20)) &&& 1023
private def getQ2 (idx : Nat) : Nat := (witsPacked >>> (40 * idx + 30)) &&& 1023

private def checkOne (idx : Nat) : Bool :=
  let k := idx + 1
  let p1 := getP1 idx
  let q1 := getQ1 idx
  let p2 := getP2 idx
  let q2 := getQ2 idx
  isPrimeB p1 && isPrimeB q1 && isPrimeB p2 && isPrimeB q2 &&
    Nat.blt p1 1000 && Nat.blt q1 1000 && Nat.blt p2 1000 && Nat.blt q2 1000 &&
    Nat.beq (digLenB p1) (digLenB q1) && Nat.beq (digLenB p2) (digLenB q2) &&
    Nat.beq (p1 * q1 + 2 * k) (p2 * q2)

private def checkTree : Nat → Nat → Bool
  | 0, lo => checkOne lo
  | d + 1, lo => checkTree d lo && checkTree d (lo + 2 ^ d)

private lemma checkTree_sound (d lo : Nat) (h : checkTree d lo = true) :
    ∀ i, lo ≤ i → i < lo + 2 ^ d → checkOne i = true := by
  induction d generalizing lo with
  | zero =>
    intro i h1 h2
    have hi : i = lo := by omega
    subst hi; exact h
  | succ d ih =>
    unfold checkTree at h
    simp only [Bool.and_eq_true] at h
    intro i h1 h2
    by_cases hlt : i < lo + 2 ^ d
    · exact ih lo h.1 i h1 hlt
    · exact ih (lo + 2 ^ d) h.2 i (by omega) (by rw [Nat.pow_succ] at h2; omega)

private lemma checkAll :
    checkTree 7 0 = true ∧ checkTree 4 128 = true ∧ checkTree 2 144 = true ∧
    checkOne 148 = true ∧ checkOne 149 = true := by
  decide +kernel

private lemma checkOne_all (idx : Nat) (hidx : idx < 150) : checkOne idx = true := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := checkAll
  by_cases h0 : idx < 128
  · exact checkTree_sound 7 0 c0 idx (by omega) (by norm_num; omega)
  · by_cases h1 : idx < 144
    · exact checkTree_sound 4 128 c1 idx (by omega) (by norm_num; omega)
    · by_cases h2 : idx < 148
      · exact checkTree_sound 2 144 c2 idx (by omega) (by norm_num; omega)
      · by_cases h3 : idx = 148
        · subst h3; exact c3
        · have : idx = 149 := by omega
          subst this; exact c4

end OMA_oeis_a083396_R1_H1

theorem OMA.solution : OMA.R_oeis_a083396_R1.H1 := by
  intro k hk150 hk1
  open OMA.S_oeis_a083396 OMA_oeis_a083396_R1_H1 in
  have hc := checkOne_all (k - 1) (by omega)
  unfold checkOne at hc
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1, hq1⟩, hp2⟩, hq2⟩, hp1lt⟩, hq1lt⟩, hp2lt⟩, hq2lt⟩, hd1⟩, hd2⟩, heq⟩ := hc
  have h1 := isPrimeB_sound hp1
  have h2 := isPrimeB_sound hq1
  have h3 := isPrimeB_sound hp2
  have h4 := isPrimeB_sound hq2
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at heq
  refine ⟨getP1 (k - 1) * getQ1 (k - 1), ?_, ?_⟩
  · refine ⟨getP1 (k - 1), getQ1 (k - 1), h1, h2, rfl, ?_⟩
    rw [digits_len_eq _ h1.one_le hp1lt, digits_len_eq _ h2.one_le hq1lt, hd1]
  · refine ⟨getP2 (k - 1), getQ2 (k - 1), h3, h4, heq, ?_⟩
    rw [digits_len_eq _ h3.one_le hp2lt, digits_len_eq _ h4.one_le hq2lt, hd2]
