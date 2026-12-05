import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1

/-!
For each possible prime-power prefix of an odd primitive abundant integer,
we compare lower bounds for its remaining prime factors against the size and
abundance conditions. Complete intervals of subset sums extend on adjoining
a prime power. For a small excess above twice the integer, divisibility by the
sum of divisors of the prefix restricts the remaining product to an explicit
residue class. A finite enumeration checks that these conditions cover every
case with thirteen distinct prime factors.

The search and subset-sum soundness layer is adapted from @PieLord757,
PR #132374, for the twelve-prime sibling. The parent reduction is by
@AndrewRegnier, PR #35047.
-/

open ArithmeticFunction

namespace OMA.WeirdSeven

def Cover (D : Finset ℕ) (L H : ℕ) : Prop :=
  ∀ z, L ≤ z → z ≤ H → ∃ T ⊆ D, T.sum id = z

lemma Cover.mono {D D' : Finset ℕ} {L H : ℕ}
    (h : Cover D L H) (hsub : D ⊆ D') : Cover D' L H := by
  intro z hl hh
  obtain ⟨T, hT, hsum⟩ := h z hl hh
  exact ⟨T, hT.trans hsub, hsum⟩

lemma Cover.extend {D : Finset ℕ} {L H a : ℕ}
    (h : Cover D L H) (hfresh : a ∉ D) (hLH : L ≤ H)
    (hgap : a ≤ H - L + 1) : Cover (insert a D) L (H + a) := by
  intro z hl hh
  by_cases hlow : z ≤ H
  · exact h.mono (Finset.subset_insert a D) z hl hlow
  · obtain ⟨T, hT, hsum⟩ := h (z - a) (by omega) (by omega)
    have hnot : a ∉ T := fun ha => hfresh (hT ha)
    refine ⟨insert a T, Finset.insert_subset_insert _ hT, ?_⟩
    rw [Finset.sum_insert hnot, hsum, id_eq]
    omega

lemma pseudoOfExcessCover {D : Finset ℕ} {L H n E : ℕ} (hn : 0 < n)
    (hD : D ⊆ n.properDivisors) (h : Cover D L H)
    (hs : sigma 1 n = 2 * n + E) (hl : L ≤ E) (hh : E ≤ H) : n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := h E hl hh
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hcomp := Finset.sum_sdiff (hT.trans hD) (f := id)
  rw [hsum] at hcomp
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  simp only [id_eq] at hcomp
  omega

def coverGaps (width : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as => decide (a ≤ width) && coverGaps (width + a) as

lemma Cover.extendList {D : Finset ℕ} {L H : ℕ} (h : Cover D L H) (hLH : L ≤ H)
    (as : List ℕ) (hd : as.Nodup) (hfresh : ∀ a ∈ as, a ∉ D)
    (hg : coverGaps (H - L + 1) as = true) :
    Cover (D ∪ as.toFinset) L (H + as.sum) := by
  induction as generalizing D H with
  | nil => simpa using h
  | cons a as ih =>
    rcases List.nodup_cons.mp hd with ⟨ha, hnd⟩
    have hag := hfresh a (by simp)
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hstep := h.extend hag hLH hg.1
    have hmore := ih hstep (by omega) hnd (fun x hx hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact ha hx
      · exact hfresh x (List.mem_cons_of_mem _ hx) hmem) (by
        rw [show H + a - L + 1 = H - L + 1 + a by omega]
        exact hg.2)
    simpa [Finset.insert_union, Finset.union_insert, Nat.add_assoc] using hmore

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

def factValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => p^e * factValue t

def geom (p : ℕ) (e : ℕ) : ℕ := ∑ i ∈ Finset.range (e+1), p^i

def factSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => geom p e * factSigma t

def factValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_) :: t => decide p.Prime && decide (p.Coprime (factValue t)) && factValid t

lemma sigmaFact (fs : List (ℕ × ℕ)) (h : factValid fs = true) :
    sigma 1 (factValue fs) = factSigma fs := by
  induction fs with
  | nil => simp [factValue, factSigma]
  | cons pe t ih =>
    obtain ⟨p,e⟩ := pe
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [factValue, factSigma, isMultiplicative_sigma.map_mul_of_coprime (h.1.2.pow_left e),
      sigma_one_apply_prime_pow h.1.1, geom, ih h.2]

end OMA.WeirdSeven

open ArithmeticFunction

namespace OMA.WeirdSeven

def raiseShell (p a u : ℕ) : Finset ℕ :=
  insert (p^a*u) (u.properDivisors.image (p^(a+1) * ·))

private lemma nextPower_not_dvd {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    ¬ p^(a+1) ∣ p^a*u := by
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
  exact hu

lemma raiseShell_notMem_image {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    p^a*u ∉ u.properDivisors.image (p^(a+1) * ·) := by
  rintro h
  obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h
  exact nextPower_not_dvd hp hu ⟨x, heq.symm⟩

lemma raiseShell_disjoint {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    Disjoint (p^a*u).properDivisors (raiseShell p a u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hnew
  rcases Finset.mem_insert.mp hnew with rfl | hi
  · exact Nat.self_notMem_properDivisors hx
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact nextPower_not_dvd hp hu ((Nat.dvd_mul_right _ _).trans (Nat.mem_properDivisors.mp hx).1)

lemma raiseShell_union {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (p*(p^a*u)).properDivisors = (p^a*u).properDivisors ∪ raiseShell p a u := by
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun heq => hu (heq ▸ dvd_zero _))
  have hk : 0 < p^a*u := Nat.mul_pos (pow_pos hp.pos _) hu0
  have hraise : p*(p^a*u) = p^(a+1)*u := by ring
  have hasc : p^a*u < p^(a+1)*u := by
    rw [← hraise]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
  have hbase : p^a*u ∣ p^(a+1)*u := Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) dvd_rfl
  rw [hraise]
  ext x
  constructor
  · intro hx
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨d,v,hd,hv,rfl⟩ := Nat.dvd_mul.mp hdiv
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    by_cases hle : i ≤ a
    · have hdk := Nat.mul_dvd_mul (Nat.pow_dvd_pow p hle) hv
      by_cases heq : p^i*v = p^a*u
      · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl heq))
      · exact Finset.mem_union_left _ (Nat.mem_properDivisors.mpr ⟨hdk, lt_of_le_of_ne (Nat.le_of_dvd hk hdk) heq⟩)
    · have hi' : i = a+1 := by omega
      subst i
      exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨v, Nat.mem_properDivisors.mpr ⟨hv, Nat.lt_of_mul_lt_mul_left hlt⟩, rfl⟩)))
  · intro hx
    rcases Finset.mem_union.mp hx with hold | hnew
    · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hold
      exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hbase, hlt.trans hasc⟩
    · rcases Finset.mem_insert.mp hnew with rfl | hscaled
      · exact Nat.mem_properDivisors.mpr ⟨hbase, hasc⟩
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hscaled
        obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hv
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl hdiv,
          (Nat.mul_lt_mul_left (pow_pos hp.pos _)).mpr hlt⟩

private lemma properSum_eq_sigmaSub (n : ℕ) : n.properDivisors.sum id = sigma 1 n - n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simp

lemma raiseShell_sum {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (sigma 1 (p^a*u) - p^a*u) + (raiseShell p a u).sum id =
      sigma 1 (p*(p^a*u)) - p*(p^a*u) := by
  rw [← properSum_eq_sigmaSub, ← properSum_eq_sigmaSub, raiseShell_union hp hu,
    Finset.sum_union (raiseShell_disjoint hp hu)]

lemma raiseShell_sum_eq_sub {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (raiseShell p a u).sum id =
      sigma 1 (p*(p^a*u)) - p*(p^a*u) - (sigma 1 (p^a*u) - p^a*u) := by
  have h := raiseShell_sum (a := a) hp hu
  omega

lemma raiseShell_sum_formula {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (raiseShell p a u).sum id = p^a*u + p^(a+1)*(sigma 1 u - u) := by
  rw [raiseShell, Finset.sum_insert (raiseShell_notMem_image hp hu),
    Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq),
    ← properSum_eq_sigmaSub, Finset.mul_sum]
  rfl

lemma Cover.raiseExponent {p a u L : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u)
    (h : Cover (p^a*u).properDivisors L (sigma 1 (p^a*u) - p^a*u - L))
    (hLH : L ≤ sigma 1 (p^a*u) - p^a*u - L) (as : List ℕ) (hd : as.Nodup)
    (hs : as.toFinset = raiseShell p a u)
    (hg : coverGaps (sigma 1 (p^a*u) - p^a*u - L - L + 1) as = true) :
    Cover (p*(p^a*u)).properDivisors L (sigma 1 (p*(p^a*u)) - p*(p^a*u) - L) := by
  have hsum : (raiseShell p a u).sum id = as.sum := by simpa [← hs] using List.sum_toFinset id hd
  have hfresh : ∀ x ∈ as, x ∉ (p^a*u).properDivisors := by
    intro x hx hold
    exact Finset.disjoint_left.mp (raiseShell_disjoint hp hu) hold (hs ▸ List.mem_toFinset.mpr hx)
  have hcover := h.extendList hLH as hd hfresh hg
  rw [hs, ← raiseShell_union hp hu] at hcover
  have hsums := raiseShell_sum (a := a) hp hu
  rw [hsum] at hsums
  convert hcover using 1
  omega

end OMA.WeirdSeven

open ArithmeticFunction
open scoped Pointwise

namespace OMA.WeirdSeven

def firstFourDivs : List (ℕ × ℕ) → Finset ℕ
  | [] => {1}
  | (p,e)::fs => ((Finset.range (e+1)).image (p^·)) * firstFourDivs fs

lemma firstFourDivs_eq {fs : List (ℕ × ℕ)} (hv : factValid fs = true) :
    firstFourDivs fs = (factValue fs).divisors := by
  induction fs with
  | nil => simp [firstFourDivs, factValue]
  | cons x fs ih =>
    obtain ⟨p,e⟩ := x
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [firstFourDivs, factValue, Nat.divisors_mul, ih hv.2, Nat.divisors_prime_pow hv.1.1,
      Finset.map_eq_image, Function.Embedding.coeFn_mk]

def firstFourShell (p e : ℕ) (fs : List (ℕ × ℕ)) : Finset ℕ :=
  let u := factValue fs
  insert (p^e * u) (((firstFourDivs fs).erase u).image (p^(e+1) * ·))

private lemma firstFourShell_eq {p e : ℕ} {fs : List (ℕ × ℕ)} (hv : factValid fs = true) :
    firstFourShell p e fs = raiseShell p e (factValue fs) := by
  rw [firstFourShell, raiseShell, firstFourDivs_eq hv]
  congr 2
  ext x
  simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hne, hd, hn⟩
    exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩
  · rintro ⟨hd, hlt⟩
    exact ⟨hlt.ne, hd, by omega⟩

def firstFourDivList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::fs => (List.range (e+1)).flatMap fun i => (firstFourDivList fs).map ((p^i) * ·)

private lemma firstFourDivList_eq (fs : List (ℕ × ℕ)) :
    (firstFourDivList fs).toFinset = firstFourDivs fs := by
  induction fs with
  | nil => simp [firstFourDivList, firstFourDivs]
  | cons x fs ih =>
    obtain ⟨p,e⟩ := x
    ext k
    simp only [firstFourDivList, firstFourDivs, List.mem_toFinset, List.mem_flatMap,
      List.mem_range, List.mem_map, Finset.mem_mul, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, y, hy, heq⟩
      exact ⟨_, ⟨i,hi,rfl⟩,y, ih ▸ List.mem_toFinset.mpr hy, heq⟩
    · rintro ⟨x, ⟨i, hi, rfl⟩, y, hy, heq⟩
      exact ⟨i,hi,y,List.mem_toFinset.mp (ih.symm ▸ hy),heq⟩

def firstFourShellList (p e : ℕ) (fs : List (ℕ × ℕ)) : List ℕ :=
  let u := factValue fs
  let ds := (firstFourDivList fs).filter (fun d => d != u)
  ((p^e*u :: ds.map (p^(e+1)*·)).dedup).insertionSort (· ≤ ·)

private lemma firstFourShellList_nd (p e : ℕ) (fs : List (ℕ × ℕ)) :
    (firstFourShellList p e fs).Nodup :=
  (List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _)

private lemma firstFourShellList_eq (p e : ℕ) (fs : List (ℕ × ℕ)) :
    (firstFourShellList p e fs).toFinset = firstFourShell p e fs := by
  ext x
  simp only [firstFourShellList, firstFourShell, List.mem_toFinset, List.mem_insertionSort,
    List.mem_dedup, List.mem_cons, List.mem_map, List.mem_filter, bne_iff_ne, Finset.mem_insert,
    Finset.mem_image, Finset.mem_erase, ← firstFourDivList_eq fs, List.mem_toFinset]
  grind

lemma firstFourShellList_spec (p e : ℕ) {fs : List (ℕ × ℕ)} (hv : factValid fs = true) :
    (firstFourShellList p e fs).Nodup ∧
    (firstFourShellList p e fs).toFinset = raiseShell p e (factValue fs) :=
  ⟨firstFourShellList_nd _ _ _, (firstFourShellList_eq _ _ _).trans (firstFourShell_eq hv)⟩

end OMA.WeirdSeven

namespace OMA.WeirdSeven

def GrowSeed (m p L : ℕ) : Prop :=
  1 ≤ L ∧ 2*L ≤ m.properDivisors.sum id ∧ ∃ xs : List ℕ,
    xs.Nodup ∧ (∀ x ∈ xs, x ∈ (p*m).properDivisors ∧ x ∉ m.properDivisors) ∧
    coverGaps (m.properDivisors.sum id-2*L+1) xs = true ∧
    p*m ≤ 2*(m.properDivisors.sum id-2*L+1+xs.sum)

end OMA.WeirdSeven

namespace OMA.WeirdSeven

lemma scaledProperMem {D x m : ℕ} (hD : 0 < D) :
    D*x ∈ (D*m).properDivisors ↔ x ∈ m.properDivisors := by
  rw [Nat.mem_properDivisors, Nat.mem_properDivisors,
    Nat.mul_dvd_mul_iff_left hD, Nat.mul_lt_mul_left hD]

lemma scaledProperSum {D m : ℕ} (hD : 0 < D) :
    D*(m.properDivisors.sum id) ≤ (D*m).properDivisors.sum id := by
  have hs : m.properDivisors.image (D * ·) ⊆ (D*m).properDivisors := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact (scaledProperMem hD).mpr hv
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  rw [Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hD heq)] at h
  simpa only [id_eq, Finset.mul_sum] using h

lemma doubleLeOfProper {x n : ℕ} (hx : x ∈ n.properDivisors) : 2*x ≤ n := by
  have hn := (Nat.mem_properDivisors.mp hx).2
  obtain ⟨c,hc,rfl⟩ := (Nat.mem_properDivisors_iff_exists (by omega : n ≠ 0)).mp hx
  rw [mul_comm x]
  exact Nat.mul_le_mul_right x hc

end OMA.WeirdSeven

namespace OMA.WeirdSeven

lemma coverGaps_scale {W W' D : ℕ} {as : List ℕ} (hg : coverGaps W as = true)
    (hw : D*W ≤ W') : coverGaps W' (as.map (D * ·)) = true := by
  induction as generalizing W W' with
  | nil => rfl
  | cons a as ih =>
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [List.map_cons, coverGaps, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(Nat.mul_le_mul_left D hg.1).trans hw,
      ih hg.2 (by rw [Nat.mul_add]; exact Nat.add_le_add_right hw _)⟩

lemma coverGaps_of_bound {W : ℕ} {bs : List ℕ} (hb : ∀ b ∈ bs, b ≤ W) :
    coverGaps W bs = true := by
  induction bs generalizing W with
  | nil => rfl
  | cons b bs ih =>
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hb b (.head _), ih (fun y hy => (hb y (.tail _ hy)).trans (Nat.le_add_right _ _))⟩

lemma coverGaps_suffix {W : ℕ} {as bs : List ℕ} (has : coverGaps W as = true)
    (hb : ∀ b ∈ bs, b ≤ W+as.sum) : coverGaps W (as++bs) = true := by
  induction as generalizing W with
  | nil => exact coverGaps_of_bound (by simpa using hb)
  | cons a as ih =>
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq] at has
    simp only [List.cons_append, coverGaps, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨has.1, ih has.2 (by simpa [Nat.add_assoc] using hb)⟩

lemma Cover.extendFinset {A B : Finset ℕ} {L H : ℕ} (h : Cover A L H)
    (hLH : L ≤ H) (hfresh : Disjoint A B) (hb : ∀ b ∈ B, b ≤ H-L+1) :
    Cover (A ∪ B) L (H+B.sum id) := by
  classical
  have hleft : ∀ b ∈ B.toList, b ∉ A := fun b hm ha =>
    Finset.disjoint_left.mp hfresh ha (Finset.mem_toList.mp hm)
  have hgap := coverGaps_of_bound (bs := B.toList) (fun b hm => hb b (Finset.mem_toList.mp hm))
  have hnew := h.extendList hLH B.toList B.nodup_toList hleft hgap
  simpa using hnew

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

abbrev GrowCover (n L : ℕ) : Prop :=
  Cover n.properDivisors L (n.properDivisors.sum id-L)

private lemma growWidth {D L S T : ℕ} (hD : 0<D) (hL : 1≤L) (hS : 2*L≤S) (hT : D*S≤T) :
    2*L ≤ T ∧ D*(S-2*L+1) ≤ T-2*L+1 := by
  have hsplit : S-2*L+1+(2*L-1)=S := by omega
  have hmul := congrArg (D*·) hsplit
  change D*(S-2*L+1+(2*L-1))=D*S at hmul
  rw [Nat.mul_add] at hmul
  have hlo := Nat.le_mul_of_pos_left (2*L-1) hD
  have hle := Nat.le_mul_of_pos_left S hD
  omega

lemma GrowSeed.raise {m p L k : ℕ} (seed : GrowSeed m p L) (hp : 0<p)
    (hk : 0<k) (hd : m ∣ k) (old : GrowCover k L) : GrowCover (p*k) L := by
  obtain ⟨D,hD⟩ := hd
  rw [Nat.mul_comm] at hD
  subst k
  have Dpos : 0<D := Nat.pos_of_mul_pos_right hk
  obtain ⟨Lpos,baseWidth,xs,nd,mem,gaps,room⟩ := seed
  let A := (D*m).properDivisors
  let F := (p*(D*m)).properDivisors
  let ys := xs.map (D*·)
  let C := A ∪ ys.toFinset
  have newWidth := growWidth Dpos Lpos baseWidth (scaledProperSum (m:=m) Dpos)
  change 2*L ≤ A.sum id ∧ D*(m.properDivisors.sum id-2*L+1) ≤ A.sum id-2*L+1 at newWidth
  have ysum : ys.sum = D*xs.sum := by
    simpa [ys] using List.sum_map_mul_left xs id D
  have ndy : ys.Nodup := nd.map (fun _ _ he => Nat.eq_of_mul_eq_mul_left Dpos he)
  have incoming (y) (hy : y∈ys) : y∈F ∧ y∉A := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hf,ha⟩ := mem x hx
    exact ⟨by simpa only [F,mul_left_comm D p m] using (scaledProperMem Dpos).mpr hf,
      fun hh => ha ((scaledProperMem Dpos).mp hh)⟩
  have keyGaps : coverGaps (A.sum id-L-L+1) ys = true :=
    coverGaps_scale gaps (by omega)
  have hLH : L ≤ A.sum id-L := by omega
  have first := old.extendList hLH ys ndy (fun x hx => (incoming x hx).2) keyGaps
  change Cover C L (A.sum id-L+ys.sum) at first
  have sub : C ⊆ F := by
    intro x hx
    rcases Finset.mem_union.mp hx with ha | hy
    · have hx := Nat.mem_properDivisors.mp ha
      exact Nat.mem_properDivisors.mpr ⟨hx.1.trans (dvd_mul_left _ _),hx.2.trans_le (Nat.le_mul_of_pos_left _ hp)⟩
    · exact (incoming x (List.mem_toFinset.mp hy)).1
  have disj : Disjoint A ys.toFinset :=
    Finset.disjoint_left.mpr (fun x hx hy => (incoming x (List.mem_toFinset.mp hy)).2 hx)
  have sumC : C.sum id = A.sum id+ys.sum := by
    rw [show C=A∪ys.toFinset from rfl, Finset.sum_union disj]
    congr 1
    simpa using List.sum_toFinset id ndy
  let R := F\C
  have disRest : Disjoint C R := by
    exact Finset.disjoint_left.mpr (fun x hx h => (Finset.mem_sdiff.mp h).2 hx)
  have rangeNew : p*(D*m) ≤ 2*((A.sum id-L+ys.sum)-L+1) := by
    have rr := Nat.mul_le_mul_left D room
    rw [Nat.mul_left_comm D 2, Nat.mul_add D,← ysum] at rr
    rw [Nat.mul_left_comm D p] at rr
    omega
  have final := first.extendFinset (B:=R) (by omega) disRest (fun x hx => by
    have hproper : x∈F := (Finset.mem_sdiff.mp hx).1
    have bound := doubleLeOfProper hproper
    change 2*x≤p*(D*m) at bound
    omega)
  rw [show C∪R=F from Finset.union_sdiff_of_subset sub] at final
  have hsR : R.sum id+C.sum id=F.sum id := Finset.sum_sdiff sub
  change Cover F L (F.sum id-L)
  rw [←hsR,sumC]
  convert final using 1; omega

lemma GrowSeed.raiseMany {m p L k : ℕ} (seed : GrowSeed m p L) (hp : 0<p)
    (hk : 0<k) (hd : m ∣ k) (old : GrowCover k L) (e : ℕ) : GrowCover (p^e*k) L := by
  induction e with
  | zero => simpa using old
  | succ e ih =>
    rw [pow_succ',mul_assoc]
    exact seed.raise hp (Nat.mul_pos (pow_pos hp _) hk) (hd.trans (dvd_mul_left _ _)) ih

end OMA.WeirdSeven

open ArithmeticFunction

namespace OMA.WeirdSeven

private lemma scaledMiddle {L H t z : ℕ} (hstep : t ≤ H - L + 1) (hLH : L ≤ H)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hzl : L + t * lo ≤ z) (hzh : z ≤ H + t * hi) :
    ∃ j, lo ≤ j ∧ j ≤ hi ∧ L + t * j ≤ z ∧ z ≤ H + t * j := by
  induction hi with
  | zero =>
    exact ⟨lo, le_rfl, hlo, hzl, by simpa [show lo = 0 by omega] using hzh⟩
  | succ k ih =>
    by_cases h : z ≤ H + t * k ∧ lo ≤ k
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih h.2 h.1
      exact ⟨j, h1, by omega, h3, h4⟩
    · refine ⟨k+1, hlo, le_rfl, ?_, hzh⟩
      by_cases heq : lo = k+1
      · simpa [← heq] using hzl
      · rw [Nat.mul_succ]
        omega

lemma scaledIndex {L A S t z : ℕ}
    (hL : 1 ≤ L) (hA : 2*L ≤ A) (hSL : 2*L ≤ S) (gap : t*L ≤ A-2*L+1)
    (hzl : L ≤ z) (hzh : z ≤ A + t*S - L) :
    ∃ j, (j = 0 ∨ (L ≤ j ∧ j ≤ S-L) ∨ j = S) ∧ L + t*j ≤ z ∧ z ≤ A-L + t*j := by
  by_cases low : z ≤ A-L
  · exact ⟨0, Or.inl rfl, by simpa using hzl, by simpa using low⟩
  by_cases high : L + t*S ≤ z
  · exact ⟨S, Or.inr (Or.inr rfl), high, by omega⟩
  have ht : t ≤ t*L := by simpa using Nat.mul_le_mul_left t hL
  have split : t*S = t*(S-L) + t*L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  obtain ⟨j, hlo, hhi, h1, h2⟩ := scaledMiddle (L := L) (H := A-L) (t := t) (z := z)
    (by omega) (by omega) L (S-L) (by omega) (by omega) (by omega)
  exact ⟨j, Or.inr (Or.inl ⟨hlo, hhi⟩), h1, h2⟩

lemma Cover.scaledChoice {D : Finset ℕ} {L S t j : ℕ} (h : Cover D L (S-L))
    (hS : D.sum id = S) (hj : j = 0 ∨ (L ≤ j ∧ j ≤ S-L) ∨ j = S) :
    ∃ U ⊆ D.image (t * ·), U.sum id = t*j := by
  by_cases ht : t = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [ht]⟩
  obtain ⟨T, hT, hv⟩ : ∃ T ⊆ D, T.sum id = j := by
    rcases hj with rfl | ⟨hlo, hhi⟩ | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact h j hlo hhi
    · exact ⟨D, le_rfl, hS⟩
  refine ⟨T.image (t * ·), Finset.image_mono _ hT, ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) heq)]
  simp only [id_eq]
  simpa [Finset.mul_sum] using congrArg (t * ·) hv

lemma Cover.addScaled {C D : Finset ℕ} {L A S t : ℕ}
    (hC : Cover C L (A-L)) (hD : Cover D L (S-L)) (hS : D.sum id = S)
    (hd : Disjoint C (D.image (t * ·))) (hL : 1 ≤ L) (hA : 2*L ≤ A)
    (hSL : 2*L ≤ S) (gap : t*L ≤ A-2*L+1) :
    Cover (C ∪ D.image (t * ·)) L (A+t*S-L) := by
  intro z hzl hzh
  obtain ⟨j, hj, h1, h2⟩ := scaledIndex hL hA hSL gap hzl hzh
  obtain ⟨T, hT, hv⟩ := hC (z - t*j) (by omega) (by omega)
  obtain ⟨U, hU, hu⟩ := hD.scaledChoice (t := t) hS hj
  exact ⟨T ∪ U, Finset.union_subset_union hT hU, by
    rw [Finset.sum_union (hd.mono hT hU), hv, hu]
    omega⟩

end OMA.WeirdSeven

open ArithmeticFunction

namespace OMA.WeirdSeven

/-- The sum of the first r powers, omitting p^r. -/
def blockPowSum (p r : ℕ) := ∑ i ∈ Finset.range r, p^i

private lemma blockPowSum_succ (p r : ℕ) :
    blockPowSum p (r+1) = blockPowSum p r + p^r := Finset.sum_range_succ ..

private lemma blockPowSum_pos (p r : ℕ) : 0 < blockPowSum p (r+1) := by
  have h := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ Finset.range (r+1) by simp)
  exact Nat.succ_le_iff.mp (by simpa [blockPowSum] using h)

/-- All proper divisors of k in the layers from 0 to r. -/
def primeBlocks (k p r : ℕ) :=
  (Finset.range (r+1)).biUnion (fun i => k.properDivisors.image (p^i * ·))

/-- Add the full divisor k in the first j layers. -/
def withBlockTops (k p e j : ℕ) :=
  primeBlocks k p e ∪ (Finset.range j).image (fun i => p^i*k)

private lemma memPrimeBlocks {k p r x : ℕ} : x ∈ primeBlocks k p r ↔
    ∃ i ≤ r, ∃ d ∈ k.properDivisors, p^i * d = x := by
  simp only [primeBlocks, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image]

private lemma blockValuation {p k d : ℕ} (hp : p.Prime) (hc : p.Coprime k)
    (hk : 0 < k) (hd : d ∣ k) (i : ℕ) : (p^i * d).factorization p = i := by
  have hnd : ¬p ∣ d := hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hd)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_dvd_of_pos hd hk).ne',
    Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hnd,
    Nat.add_zero]

lemma primeBlocks_disjoint_next {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime k) (r : ℕ) :
    Disjoint (primeBlocks k p r) (k.properDivisors.image (p^(r+1) * ·)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,d,hd,rfl⟩ := memPrimeBlocks.mp hx
  obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp hy
  have h := congrArg (fun n : ℕ => n.factorization p) heq
  simp only [blockValuation hp hc hk (Nat.mem_properDivisors.mp hv).1,
    blockValuation hp hc hk (Nat.mem_properDivisors.mp hd).1] at h
  omega

lemma blockTop_fresh {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (e j : ℕ) : p^j * k ∉ withBlockTops k p e j := by
  intro hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨i,hi,d,hd,heq⟩ := memPrimeBlocks.mp h
    have v := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [blockValuation hp hc hk (Nat.mem_properDivisors.mp hd).1,
      blockValuation hp hc hk dvd_rfl] at v
    subst i
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) heq
    have := (Nat.mem_properDivisors.mp hd).2
    omega
  · obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp h
    have v := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [blockValuation hp hc hk dvd_rfl] at v
    exact (Finset.mem_range.mp hi).ne v

lemma primeBlocks_subset_proper {k p e : ℕ} (hp : p.Prime) :
    primeBlocks k p e ⊆ (k*p^e).properDivisors := by
  intro x hx
  obtain ⟨i,hi,d,hd,rfl⟩ := memPrimeBlocks.mp hx
  obtain ⟨hdk,hlt⟩ := Nat.mem_properDivisors.mp hd
  rw [mul_comm k]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow p hi) hdk,
    (Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos i)).trans_le
      (Nat.mul_le_mul_right k (Nat.pow_le_pow_right hp.pos hi))⟩

lemma withBlockTops_subset_proper {k p e : ℕ} (hp : p.Prime) (hk : 0 < k) :
    withBlockTops k p e e ⊆ (k*p^e).properDivisors := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact primeBlocks_subset_proper hp h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have h := Finset.mem_range.mp hi
    rw [mul_comm k]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow p h.le) dvd_rfl,
      Nat.mul_lt_mul_of_pos_right ((pow_right_strictMono₀ hp.one_lt) h) hk⟩


private lemma primeBlocksCover {p k S L e : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (hL : 1 ≤ L) (hS : 2*L ≤ S) (hsum : k.properDivisors.sum id = S)
    (hbase : Cover k.properDivisors L (S-L))
    (hgap : ∀ i < e, p^(i+1)*L ≤ S*blockPowSum p (i+1) - 2*L + 1) :
    Cover (primeBlocks k p e) L (S*blockPowSum p (e+1)-L) := by
  induction e with
  | zero => simpa [primeBlocks, blockPowSum] using hbase
  | succ e ih =>
    have hold := ih fun i hi => hgap i (by omega)
    have ha : S ≤ S * blockPowSum p (e+1) := Nat.le_mul_of_pos_right S (blockPowSum_pos p e)
    have hnew := hold.addScaled hbase hsum (primeBlocks_disjoint_next hp hk hc e) hL
      (hS.trans ha) hS (hgap e (by omega))
    rw [primeBlocks, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    change Cover (primeBlocks k p e ∪ _) L _
    rw [blockPowSum_succ p (e+1), Nat.mul_add, Nat.mul_comm S (p^(e+1))]
    exact hnew

private lemma blockTopCover {p k S L e j : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (hS : 2*L ≤ S)
    (hbase : Cover (primeBlocks k p e) L (S*blockPowSum p (e+1)-L))
    (hgap : ∀ i < j, k*p^i ≤ S*blockPowSum p (e+1) + k*blockPowSum p i - 2*L + 1) :
    Cover (withBlockTops k p e j) L
      (S*blockPowSum p (e+1) + k*blockPowSum p j - L) := by
  induction j with
  | zero => simpa [withBlockTops, blockPowSum] using hbase
  | succ j ih =>
    have hold := ih fun i hi => hgap i (by omega)
    have hA : 2*L ≤ S*blockPowSum p (e+1) :=
      hS.trans (Nat.le_mul_of_pos_right S (blockPowSum_pos p e))
    have hg := hgap j (by omega)
    rw [mul_comm k (p^j)] at hg
    have hnew := hold.extend (blockTop_fresh hp hk hc e j) (by omega) (by omega)
    rw [withBlockTops, Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    change Cover (insert _ (withBlockTops k p e j)) L _
    rw [blockPowSum_succ p j, Nat.mul_add, Nat.mul_comm k (p^j)]
    convert hnew using 1
    omega

/-- Extend a middle interval of subset sums from the proper divisors of k to
those of k*p^e. The two gap hypotheses correspond to adding all scaled
copies of the original proper divisors and then the missing copies of k. -/
lemma coverPrimePowerBlocks {k p e L S : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime k) (hsigma : sigma 1 k = S+k) (hL : 1 ≤ L)
    (hS : 2*L ≤ S) (hbase : Cover k.properDivisors L (S-L))
    (hblocks : ∀ i < e, p^(i+1)*L ≤ S*blockPowSum p (i+1) - 2*L + 1)
    (htops : ∀ j < e, k*p^j ≤ S*blockPowSum p (e+1) + k*blockPowSum p j - 2*L + 1) :
    Cover (k*p^e).properDivisors L (sigma 1 (k*p^e)-k*p^e-L) := by
  have hsum : k.properDivisors.sum id = S := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsigma
    exact Nat.add_right_cancel hsigma
  have h := primeBlocksCover hp hk hc hL hS hsum hbase hblocks
  have result := (blockTopCover hp hk hc hS h htops).mono (withBlockTops_subset_proper hp hk)
  have heq : sigma 1 (k*p^e) =
      S*blockPowSum p (e+1) + k*blockPowSum p e + k*p^e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right e),
      sigma_one_apply_prime_pow hp, hsigma]
    change (S+k) * blockPowSum p (e+1) = _
    rw [blockPowSum_succ]
    ring
  rw [heq, Nat.add_sub_cancel]
  exact result

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

private lemma powerLeBlock {p i r : ℕ} (hi : i < r) : p^i ≤ blockPowSum p r := by
  exact Finset.single_le_sum (f := fun j => p^j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)

private lemma scaleSlack {A B L t : ℕ} (hL : 1 ≤ L) (h : A+2*L ≤ B+1)
    (ht : 0<t) : t*A+2*L ≤ t*B+1 := by
  have slack : 2*L - 1 + 1 = 2*L := by omega
  have a : A+(2*L-1) ≤ B := by omega
  have m := Nat.mul_le_mul_left t a
  have w := Nat.le_mul_of_pos_left (2*L-1) ht
  rw [Nat.mul_add] at m
  omega

lemma coverPrimePowerScalar {k p e L S : ℕ} (hp : p.Prime) (hk : 0<k)
    (hc : p.Coprime k) (hs : sigma 1 k = S+k) (hL : 1≤L) (hS : 2*L≤S)
    (base : Cover k.properDivisors L (S-L))
    (small : p*L+2*L ≤ S+1) (large : k+2*L ≤ p*S+1) :
    Cover (k*p^e).properDivisors L (sigma 1 (k*p^e)-k*p^e-L) := by
  apply coverPrimePowerBlocks hp hk hc hs hL hS base
  · intro i hi
    have h := scaleSlack hL small (pow_pos hp.pos i)
    have le := Nat.mul_le_mul_left S (powerLeBlock (p:=p) (Nat.lt_succ_self i))
    rw [pow_succ]
    rw [← Nat.mul_assoc] at h
    rw [Nat.mul_comm S (p^i)] at le
    change p^i*S ≤ S*blockPowSum p (i+1) at le
    omega
  · intro j hj
    have h := scaleSlack hL large (pow_pos hp.pos j)
    have le := Nat.mul_le_mul_left S (powerLeBlock (p:=p) (show j+1 < e+1 by omega))
    rw [pow_succ, Nat.mul_comm S (_*_), Nat.mul_assoc] at le
    rw [Nat.mul_comm (p^j) k] at h
    omega

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

lemma primePowerMap_value (ps : List ℕ) (e : ℕ → ℕ) :
    factValue (ps.map fun p => (p, e p)) = (ps.map fun p => p ^ e p).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [factValue, ih]

lemma primePowerMap_coprime {p : ℕ} (hp : p.Prime) (e : ℕ → ℕ) (ps : List ℕ)
    (hprime : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    p.Coprime (factValue (ps.map fun q => (q, e q))) := by
  induction ps with
  | nil => simp [factValue]
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hq := hprime q (by simp)
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨((Nat.coprime_primes hp hq).mpr hnot.1).pow_right _, ih
      (fun r hr => hprime r (List.mem_cons_of_mem _ hr)) hnot.2⟩

lemma primePowerMap_valid (ps : List ℕ) (e : ℕ → ℕ) (hd : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) : factValid (ps.map fun p => (p, e p)) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hd⟩
    have hp := hprime p (by simp)
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, factValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp, primePowerMap_coprime hp e ps ht hnot⟩, ih hd ht⟩

lemma factors_of_primeFactorsList {n : ℕ} (hn : n ≠ 0) (ps : List ℕ) (hd : ps.Nodup)
    (hs : ps.toFinset = n.primeFactors) :
    let fs := ps.map fun p => (p, n.factorization p)
    factValue fs = n ∧ factValid fs = true ∧ ∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2 := by
  dsimp only
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors :=
    hs ▸ List.mem_toFinset.mpr hp
  refine ⟨?_, primePowerMap_valid ps n.factorization hd
    (fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp)), ?_⟩
  · rw [primePowerMap_value, ← List.prod_toFinset _ hd, hs]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro pe hpe
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpe
    have hprime := Nat.prime_of_mem_primeFactors (hmem p hp)
    exact ⟨hprime, hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (hmem p hp))⟩

lemma factValue_append_factors (xs ys : List (ℕ × ℕ)) :
    factValue (xs ++ ys) = factValue xs * factValue ys := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih => rcases a with ⟨p,e⟩; simp [factValue, ih, mul_assoc]

lemma factValid_append_split {xs ys : List (ℕ × ℕ)} (h : factValid (xs ++ ys) = true) :
    factValid xs = true ∧ factValid ys = true ∧ (factValue xs).Coprime (factValue ys) := by
  induction xs with
  | nil => simpa [factValid, factValue] using h
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [List.cons_append, factValid, Bool.and_eq_true, decide_eq_true_eq,
      factValue_append_factors, Nat.coprime_mul_iff_right] at h
    obtain ⟨hx,hy,hxy⟩ := ih h.2
    exact ⟨by simpa only [factValid, Bool.and_eq_true, decide_eq_true_eq] using And.intro (And.intro h.1.1 h.1.2.1) hx, hy,
      Nat.coprime_mul_iff_left.mpr ⟨h.1.2.2.pow_left e, hxy⟩⟩

lemma factValue_pos_of_valid {xs : List (ℕ × ℕ)} (hv : factValid xs = true) :
    0 < factValue xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact Nat.mul_pos (pow_pos hv.1.1.pos _) (ih hv.2)

lemma factValue_one_lt_of_nonempty {xs : List (ℕ × ℕ)} (hv : factValid xs = true)
    (hexp : ∀ pe ∈ xs, 0 < pe.2) (hne : xs ≠ []) : 1 < factValue xs := by
  obtain ⟨⟨p,e⟩,tail,rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have he := hexp (p,e) (by simp)
  have hpow : 1 < p ^ e := one_lt_pow₀ hv.1.1.one_lt (Nat.ne_of_gt he)
  exact hpow.trans_le (Nat.le_mul_of_pos_right _ (factValue_pos_of_valid hv.2))

lemma prefixSigmaLt {pre tail : List (ℕ × ℕ)} {n : ℕ}
    (hval : factValue (pre ++ tail) = n) (hv : factValid (pre ++ tail) = true)
    (hexp : ∀ pe ∈ tail, 0 < pe.2) (ht : tail ≠ [])
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) :
    factSigma pre < 2 * factValue pre := by
  obtain ⟨hpre, htail, _⟩ := factValid_append_split hv
  have hp := factValue_pos_of_valid hpre
  have hgt := factValue_one_lt_of_nonempty htail hexp ht
  rw [factValue_append_factors] at hval
  have hlt : factValue pre < n := by
    rw [← hval]
    simpa using (Nat.mul_lt_mul_of_pos_left hgt hp)
  have hd := primitive _ (Nat.mem_properDivisors.mpr ⟨⟨_, hval.symm⟩, hlt⟩)
  rw [← sigmaFact pre hpre, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hd
  omega

end OMA.WeirdSeven

namespace OMA.WeirdSeven

private lemma deficitSplit {k s : ℕ} (hd : s < 2*k) (q : ℕ) :
    q*(2*k-s) + s*q = 2*k*q := by
  calc
    _ = ((2*k-s)+s)*q := by ring
    _ = _ := by rw [Nat.sub_add_cancel hd.le]

private lemma predMulAdd (x y : ℕ) (hx : 0 < x) : (x-1)*y+y = x*y := by
  calc
    _ = ((x-1)+1)*y := by ring
    _ = _ := by rw [Nat.sub_add_cancel hx]

lemma terminalRemovedLower {h u q : ℕ} (hd : u < 2*h)
    (hprev : u*(q+1) < 2*h*q) : u/(2*h-u) < q := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hs := deficitSplit hd q
  rw [Nat.mul_add, Nat.mul_one] at hprev
  omega

lemma terminalRepeatedBounds {k s q : ℕ} (hd : s < 2*k)
    (hprev : s*(q+1) < 2*k*q) (hcap : 2*k*(q-1) < s*q) :
    s < q*(2*k-s) ∧ q*(2*k-s) < s+(2*k-s) ∧ q = s/(2*k-s)+1 := by
  have hdiv := terminalRemovedLower hd hprev
  have hlo := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*k-s)).mp hdiv
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hdiv
  have hscale := predMulAdd q (2*k) hq
  rw [Nat.mul_comm (q-1), Nat.mul_comm q] at hscale
  have hsplit := deficitSplit hd q
  have hhi : q*(2*k-s) < s+(2*k-s) := by omega
  have hpred := predMulAdd q (2*k-s) hq
  have hpredDiv : q-1 ≤ s/(2*k-s) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  exact ⟨hlo, hhi, by omega⟩

lemma terminalLinearBounds {k s q cap : ℕ} (hd : s < 2*k)
    (hab : 2*k*q < s*(q+1)) (hcap : k*q < cap) :
    q ≤ (s-1)/(2*k-s) ∧ q ≤ (cap-1)/k ∧ s*(q+1)-2*k*q = s-(2*k-s)*q := by
  have hsplit := deficitSplit hd q
  rw [Nat.mul_add, Nat.mul_one] at hab ⊢
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),
    (Nat.le_div_iff_mul_le (by omega)).mpr ?_, ?_⟩
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.mul_comm (2*k-s)]
    omega

end OMA.WeirdSeven

namespace OMA.WeirdSeven.H3

def cap : ℕ := 10^21

def scalarRange (L k s lo hi : ℕ) : Bool :=
  let S := s-k
  decide (2*L ≤ S) && decide (hi*L+2*L ≤ S+1) && decide (k+2*L ≤ lo*S+1)

def geomExec (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geomExec q e*q+1

/-- Tests exponents from 2 through 9; z and g are the preceding power and sum. -/
def repeatedOK (L k s q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, z, g =>
    let n := k*(z*q)
    let y := s*(g*q+1)
    if cap ≤ n ∨ 2*k*z ≤ s*g then true
    else if 2*n < y then scalarRange L k s q q && decide (2*n+L ≤ y)
    else repeatedOK L k s q fuel (z*q) (g*q+1)

/-- Every feasible largest factor q^e, q ≥ first and 1 ≤ e ≤ 9, must satisfy
the scalar block inequalities and its abundance excess must be ≥ L. -/
def terminalOK (L k s first : ℕ) : Bool :=
  if 2*k ≤ s then true else
    let d := 2*k-s
    let hi := min ((s-1)/d) ((cap-1)/k)
    let q := s/d+1
    (decide (hi < first) || (scalarRange L k s first hi && decide (hi*d+L ≤ s))) &&
    (decide (q < first ∨ 2*k ≤ q*d ∨ cap ≤ k*q*q) ||
      repeatedOK L k s q 8 q (q+1))

/-- Side conditions on a nonempty remaining suffix of r large prime factors. -/
def excluded (k s first r : ℕ) : Bool :=
  let up := first^r
  decide (cap ≤ k*up) || decide (s*up ≤ 2*k*(first-1)^r)

/-- Every exponent with remaining factors. x,y describe the prefix including
the selected power; next is called only on a feasible deficient prefix. -/
def eachPower (k s p first r : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if cap ≤ x*first^r ∨ 2*x ≤ y then true
    else (excluded x y first r || next x y) && eachPower k s p first r next fuel zz gg

/-- 'ps' is an increasing list of the remaining possible primes. The
sentinel guard checks that all larger primes can be discarded. -/
def eachPrime (L k s r sentinel : ℕ) (next : ℕ → ℕ → ℕ → List ℕ → Bool) :
    List ℕ → Bool
  | [] => excluded k s sentinel (r+1)
  | p :: ps =>
    if excluded k s p (r+1) then true else
      let first := ps.headD sentinel
      let checked := eachPower k s p first r
        (fun x y => scalarRange L k s p p && next x y first ps) 16 1 1
      checked && eachPrime L k s r sentinel next ps

/-- First four prime powers have been selected and their proper divisor cover
proved. 'ps' starts immediately after their largest prime. -/
def afterFourOK (L k s sentinel : ℕ) (ps : List ℕ) : Bool :=
  decide (2*k ≤ s) || eachPrime L k s 2 sentinel
    (fun x y _ rest => eachPrime L x y 1 sentinel
      (fun u v first _ => terminalOK L u v first) rest) ps

end OMA.WeirdSeven.H3

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3

namespace OMA.WeirdThirteen

abbrev SeedLookup := List (ℕ×ℕ) → Option ℕ

def SeedLookupSound (find : SeedLookup) : Prop :=
  ∀ {fs L}, find fs = some L → GrowCover (factValue fs) L

/-- A zero label asks for an initial seed. A failed scalar extension of a positive
label asks for a repair of the complete new prefix. -/
def coverStep (seed repair : SeedLookup) (fs : List (ℕ×ℕ)) (k s L p e : ℕ) : ℕ :=
  let newFs := fs ++ [(p,e)]
  if L = 0 then (seed newFs).getD 0 else
    if scalarRange L k s p p then L else (repair newFs).getD 0

private lemma positiveLookup {find : SeedLookup} (sound : SeedLookupSound find)
    (fs : List (ℕ×ℕ)) (hpos : 0 < (find fs).getD 0) :
    GrowCover (factValue fs) ((find fs).getD 0) := by
  cases h : find fs with
  | none => simp [h] at hpos
  | some L => simpa [h] using (sound h)

private lemma stepSigma (n : ℕ) : sigma 1 n = n.properDivisors.sum id + n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

lemma scalarGrowStep {pre : List (ℕ×ℕ)} {p e L : ℕ}
    (valid : factValid (pre ++ [(p,e)]) = true) (he : 0 < e)
    (hL : 0 < L) (base : GrowCover (factValue pre) L)
    (check : scalarRange L (factValue pre) (factSigma pre) p p = true) :
    GrowCover (factValue (pre ++ [(p,e)])) L := by
  obtain ⟨hv, hs, hcop⟩ := factValid_append_split valid
  have hp : p.Prime := by simpa [factValid, factValue] using hs
  have hc : p.Coprime (factValue pre) :=
    (Nat.coprime_pow_left_iff he _ _).mp (by simpa [factValue] using hcop.symm)
  have hm := sigmaFact pre hv
  rw [stepSigma] at hm
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq, ← hm, Nat.add_sub_cancel] at check
  obtain ⟨⟨hS,small⟩,large⟩ := check
  have h := coverPrimePowerScalar (e:=e) hp (factValue_pos_of_valid hv) hc (stepSigma _)
    hL hS base small large
  rw [stepSigma, Nat.add_sub_cancel] at h
  simpa only [factValue_append_factors, factValue, Nat.mul_one] using h

lemma coverStep_sound {seed repair : SeedLookup} (seedOk : SeedLookupSound seed)
    (repairOk : SeedLookupSound repair) {pre : List (ℕ×ℕ)} {p e L : ℕ}
    (hv : factValid (pre ++ [(p,e)]) = true) (he : 0 < e)
    (base : L = 0 ∨ GrowCover (factValue pre) L) :
    let L' := coverStep seed repair pre (factValue pre) (factSigma pre) L p e
    0 < L' → GrowCover (factValue (pre ++ [(p,e)])) L' := by
  dsimp only [coverStep]
  split
  · exact positiveLookup seedOk _
  · rename_i hn
    split
    · rename_i hgood
      exact fun hL => scalarGrowStep hv he hL (base.resolve_left hn) hgood
    · exact positiveLookup repairOk _

end OMA.WeirdThirteen

namespace OMA.WeirdThirteen

abbrev StopTest13 := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- Products of the first m lower bounds and of their predecessors. -/
def minRest13 (sentinel : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | m+1, [] => (sentinel^(m+1), (sentinel-1)^(m+1))
  | m+1, p::ps =>
    let z := minRest13 sentinel m ps
    (p*z.1, (p-1)*z.2)

def cut13 (k s u v : ℕ) : Bool :=
  decide (10^21 ≤ k*u ∨ s*u ≤ 2*k*v)

/-- Try successive exponents at p while the new proper prefix can still occur. -/
def powers13 (k s p u : ℕ) (step : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1, e, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if 10^21 ≤ x*u ∨ 2*x ≤ y then true
    else step (e+1) x y && powers13 k s p u step fuel (e+1) zz gg

/-- Enumerate possible next primes. An exhausted atlas still requires a cutoff. -/
def primes13 (sentinel r k s : ℕ)
    (step : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] =>
    let z := minRest13 sentinel (r+1) []
    cut13 k s z.1 z.2
  | p::ps =>
    let z := minRest13 sentinel r ps
    cut13 k s (p*z.1) ((p-1)*z.2) ||
      (powers13 k s p z.1 (fun e x y => step p e x y ps) 48 0 1 1 &&
       primes13 sentinel r k s step ps)

def guarded13 (stop : StopTest13) (sentinel remaining k s L : ℕ) (ps : List ℕ) : Bool :=
  let z := minRest13 sentinel remaining ps
  decide (2*k ≤ s) || cut13 k s z.1 z.2 ||
    (decide (0 < L) && stop k s L (ps.headD sentinel) remaining z.1)

/-- Every unresolved prefix with one prime left explicitly fails. -/
def dfs13 (stop : StopTest13) (seed repair : SeedLookup) (sentinel : ℕ) :
    ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | 1, _, k, s, L, ps => guarded13 stop sentinel 1 k s L ps
  | r+2, fs, k, s, L, ps =>
    guarded13 stop sentinel (r+2) k s L ps ||
      primes13 sentinel (r+1) k s (fun p e x y post =>
        dfs13 stop seed repair sentinel (r+1) (fs ++ [(p,e)]) x y
          (coverStep seed repair fs k s L p e) post) ps

lemma guarded13_cases {stop : StopTest13} {sentinel remaining k s L : ℕ} {ps : List ℕ}
    (ok : guarded13 stop sentinel remaining k s L ps = true) :
    (2*k ≤ s) ∨
      (cut13 k s (minRest13 sentinel remaining ps).1
        (minRest13 sentinel remaining ps).2 = true) ∨
      (0 < L ∧ stop k s L (ps.headD sentinel) remaining
        (minRest13 sentinel remaining ps).1 = true) := by
  simpa only [guarded13, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    or_assoc] using ok

lemma dfs13_cases {stop : StopTest13} {seed repair : SeedLookup}
    {sentinel r k s L : ℕ} {fs : List (ℕ×ℕ)} {ps : List ℕ}
    (ok : dfs13 stop seed repair sentinel (r+2) fs k s L ps = true) :
    guarded13 stop sentinel (r+2) k s L ps = true ∨
    primes13 sentinel (r+1) k s (fun p e x y post =>
      dfs13 stop seed repair sentinel (r+1) (fs ++ [(p,e)]) x y
        (coverStep seed repair fs k s L p e) post) ps = true := by
  simpa only [dfs13, Bool.or_eq_true] using ok

end OMA.WeirdThirteen

namespace OMA.WeirdThirteen

/-- All children that the exponent loop visits before its numerical cutoff. -/
def powerChildren13 {α : Type} (k s p u : ℕ) (emit : ℕ → ℕ → ℕ → α) :
    ℕ → ℕ → ℕ → ℕ → List α
  | 0, _, _, _ => []
  | fuel+1, e, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if 10^21 ≤ x*u ∨ 2*x ≤ y then []
    else emit (e+1) x y :: powerChildren13 k s p u emit fuel (e+1) zz gg

lemma powerChildren_spec13 {α : Type} (k s p u : ℕ) (emit : ℕ → ℕ → ℕ → α)
    (ok : α → Bool) (fuel e z g : ℕ) :
    (powerChildren13 k s p u emit fuel e z g).all ok =
      powers13 k s p u (fun e x y => ok (emit e x y)) fuel e z g := by
  induction fuel generalizing e z g with
  | zero => rfl
  | succ fuel ih => simp only [powerChildren13, powers13]; split <;> simp [ih]

/-- An exhausted atlas is accepted only when its sentinel gives a cutoff. -/
def primeChildren13 {α : Type} (v r k s : ℕ) (emit : ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    List ℕ → Option (List α)
  | [] => let z := minRest13 v (r+1) []
          if cut13 k s z.1 z.2 then some [] else none
  | p::ps =>
    let z := minRest13 v r ps
    if cut13 k s (p*z.1) ((p-1)*z.2) then some []
    else (primeChildren13 v r k s emit ps).map fun tail =>
      powerChildren13 k s p z.1 (fun e x y => emit p e x y ps) 48 0 1 1 ++ tail

lemma primeChildren_spec13 {α : Type} (v r k s : ℕ)
    (emit : ℕ → ℕ → ℕ → ℕ → List ℕ → α) (ok : α → Bool) (ps : List ℕ) :
    ((primeChildren13 v r k s emit ps).map (List.all · ok)).getD false =
      primes13 v r k s (fun p e x y post => ok (emit p e x y post)) ps := by
  induction ps with
  | nil => simp only [primeChildren13, primes13]; split <;> simp_all
  | cons p ps ih =>
    rw [primeChildren13, primes13]
    split
    · simp_all
    · rename_i h
      rw [← ih]
      cases hh : primeChildren13 v r k s emit ps <;>
        simp_all [List.all_append, powerChildren_spec13]

structure KernelNode13 where
  fs : List (ℕ × ℕ)
  k : ℕ
  s : ℕ
  L : ℕ
  post : List ℕ
  deriving DecidableEq, Repr

def nodeTest13 (stop : StopTest13) (seed repair : SeedLookup) (v r : ℕ) (n : KernelNode13) : Bool :=
  dfs13 stop seed repair v r n.fs n.k n.s n.L n.post

def childNodes13 (seed repair : SeedLookup) (v r : ℕ) (n : KernelNode13) :
    Option (List KernelNode13) :=
  primeChildren13 v (r+1) n.k n.s (fun p e x y post =>
    ⟨n.fs ++ [(p,e)], x, y, coverStep seed repair n.fs n.k n.s n.L p e, post⟩) n.post

/-- Discharge the enumeration using a separately verified list of successor states.
The successor certificates can be opaque theorems. -/
lemma nodeOfChildren13 (stop : StopTest13) (seed repair : SeedLookup)
    (v r : ℕ) (n : KernelNode13) (children : List KernelNode13)
    (enumerated : childNodes13 seed repair v r n = some children)
    (closed : children.all (nodeTest13 stop seed repair v (r+1)) = true) :
    nodeTest13 stop seed repair v (r+2) n = true := by
  unfold childNodes13 at enumerated
  have h := primeChildren_spec13 v (r+1) n.k n.s
    (fun p e x y post => KernelNode13.mk (n.fs ++ [(p,e)]) x y
      (coverStep seed repair n.fs n.k n.s n.L p e) post)
    (nodeTest13 stop seed repair v (r+1)) n.post
  rw [enumerated] at h
  change children.all _ = _ at h
  rw [closed] at h
  change dfs13 _ _ _ _ _ _ _ _ _ _ = _
  rw [dfs13, Bool.or_eq_true]
  exact Or.inr h.symm

lemma kernelAllJoin13 {α : Type} {ok : α → Bool} {xs ys : List α}
    (left : xs.all ok = true) (right : ys.all ok = true) :
    (xs ++ ys).all ok = true := by simp [List.all_append, left, right]

lemma kernelAllOne13 {α : Type} {ok : α → Bool} {x : α} (h : ok x = true) :
    [x].all ok = true := by simp [h]

end OMA.WeirdThirteen

/- Batch certificates for consecutive children in a DFS frontier. -/
namespace OMA.WeirdThirteen

def childSlice13 {α : Type} (ok : α → Bool) (xs : List α) (i width : ℕ) : Prop :=
  ((xs.drop i).take width).all ok = true

def childSuffix13 {α : Type} (ok : α → Bool) (xs : List α) (i : ℕ) : Prop :=
  (xs.drop i).all ok = true

instance {α : Type} {ok : α → Bool} {xs : List α} {i width : ℕ} :
    Decidable (childSlice13 ok xs i width) := inferInstanceAs (Decidable (_ = true))

lemma suffixOfSlice13 {α : Type} {ok : α → Bool} {xs : List α} {i width : ℕ}
    (batch : childSlice13 ok xs i width) (tail : childSuffix13 ok xs (i+width)) :
    childSuffix13 ok xs i := by
  change (xs.drop i).all ok = true
  rw [← List.drop_take_append_drop xs i width, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨batch,tail⟩

lemma suffixEnd13 {α : Type} {ok : α → Bool} {xs : List α} {i : ℕ}
    (ended : xs.drop i = []) : childSuffix13 ok xs i := by simp [childSuffix13, ended]

lemma sliceOne13 {α : Type} {ok : α → Bool} {xs : List α} {i : ℕ} {x : α}
    (one : (xs.drop i).take 1 = [x]) (accepted : ok x = true) :
    childSlice13 ok xs i 1 := by simp [childSlice13, one, accepted]

lemma nodeOfSuffix13 {stop : StopTest13} {seed repair : SeedLookup} {v r : ℕ} {n : KernelNode13}
    (present : (childNodes13 seed repair v r n).isSome = true)
    (closed : childSuffix13 (nodeTest13 stop seed repair v (r+1))
      ((childNodes13 seed repair v r n).getD []) 0) :
    nodeTest13 stop seed repair v (r+2) n = true := by
  cases hc : childNodes13 seed repair v r n with
  | none => simp [hc] at present
  | some xs =>
    exact nodeOfChildren13 stop seed repair v r n xs hc (by simpa [childSuffix13,hc] using closed)
end OMA.WeirdThirteen

namespace OMA.WeirdSeven

lemma factValuePos {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) : 0 < factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    have h : 2 ≤ p := (pr _ (.head _)).1
    exact Nat.mul_pos (pow_pos (by omega : 0 < p) e)
      (ih fun a ha => pr a (.tail _ ha))

lemma minProdLe {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) : (t.map Prod.fst).prod ≤ factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hp,he⟩ := pr (p,e) (.head _)
    change 2 ≤ p at hp
    change 1 ≤ e at he
    have h : p^1 ≤ p^e := Nat.pow_le_pow_right (by omega) he
    rw [pow_one] at h
    exact Nat.mul_le_mul h (ih fun a ha => pr a (.tail _ ha))

private lemma sigmaProdLeValueProd {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) :
    factSigma t * (t.map fun a => a.1 - 1).prod ≤ factValue t * (t.map Prod.fst).prod := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    have hp : 2 ≤ p := (pr _ (.head _)).1
    have hg : geom p e * (p - 1) ≤ p^e * p := by
      rw [geom, geom_sum_mul_of_one_le (show 1 ≤ p by omega), pow_succ]
      exact Nat.sub_le _ _
    have ht := ih fun a ha => pr a (.tail _ ha)
    simpa only [factSigma, factValue, List.map_cons, List.prod_cons, mul_comm, mul_left_comm,
      mul_assoc] using Nat.mul_le_mul hg ht

lemma upperForTrace {x y : ℕ} {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2)
    (ab : 2 * (x * factValue t) < y * factSigma t) :
    2*x*(t.map fun a => a.1-1).prod < y*(t.map Prod.fst).prod := by
  have hpos : 0 < (t.map fun a => a.1 - 1).prod := by
    apply List.prod_pos
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (pr a ha).1)
  have h₁ := Nat.mul_lt_mul_of_pos_right ab hpos
  have h₂ := Nat.mul_le_mul_left y (sigmaProdLeValueProd pr)
  refine lt_of_mul_lt_mul_right (a := factValue t) ?_ (Nat.zero_le _)
  calc
    _ = (2 * (x * factValue t)) * (t.map fun a => a.1-1).prod := by ac_rfl
    _ < _ := h₁
    _ = y * (factSigma t * (t.map fun a => a.1-1).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

end OMA.WeirdSeven

namespace OMA.WeirdSeven

private lemma prefixProductFloor {t : List (ℕ × ℕ)} {p : ℕ}
    (h : ∀ a ∈ t, p ≤ a.1) :
    p^t.length ≤ (t.map Prod.fst).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

private lemma commonPrimeRatio {t : List (ℕ × ℕ)} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ a ∈ t, p ≤ a.1) :
    (p-1)^t.length * (t.map Prod.fst).prod ≤
    p^t.length * (t.map fun a => a.1-1).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    have hq := h a (.head _)
    have h1 : p-1 + 1 = p := by omega
    have h2 : a.1-1 + 1 = a.1 := by omega
    have step : (p-1) * a.1 ≤ p * (a.1-1) := by
      nlinarith only [h1, h2, hq, congrArg (fun n => n * a.1) h1,
        congrArg (fun n => p * n) h2]
    have sub := ih fun b hb => h b (.tail _ hb)
    simpa only [List.length_cons, List.map_cons, List.prod_cons, pow_succ, mul_assoc,
      mul_comm, mul_left_comm] using Nat.mul_le_mul step sub

/-- Bound the next prime from the size and abundance of every completion. -/
lemma prefixCut {k s p cap : ℕ} {t : List (ℕ × ℕ)}
    (hp : 2 ≤ p) (h : ∀ a ∈ t, p ≤ a.1 ∧ 1 ≤ a.2)
    (hcap : k*factValue t < cap) (hab : 2*(k*factValue t) < s*factSigma t) :
    k*p^t.length < cap ∧ 2*k*(p-1)^t.length < s*p^t.length := by
  have hmin := fun a ha => (h a ha).1
  have hfac : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2 :=
    fun a ha => ⟨hp.trans (h a ha).1, (h a ha).2⟩
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left k ((prefixProductFloor hmin).trans (minProdLe hfac))) hcap, ?_⟩
  have hab' := upperForTrace hfac hab
  have hr := commonPrimeRatio hp hmin
  let D := (t.map fun a => a.1-1).prod
  refine lt_of_mul_lt_mul_right (a := D) ?_ (Nat.zero_le _)
  calc
    (2*k*(p-1)^t.length)*D = (2*k*D)*(p-1)^t.length := by ac_rfl
    _ < (s*(t.map Prod.fst).prod)*(p-1)^t.length :=
      Nat.mul_lt_mul_of_pos_right hab' (pow_pos (by omega) _)
    _ = s*((p-1)^t.length*(t.map Prod.fst).prod) := by ac_rfl
    _ ≤ s*(p^t.length*D) := Nat.mul_le_mul_left s hr
    _ = _ := by ac_rfl

/-- A homogeneous form of Bernoulli's inequality, valid for every positive p. -/
private lemma prefixBernoulli {p : ℕ} (hp : 0 < p) (m : ℕ) :
    p^(m+1) ≤ p*(p-1)^m + m*p^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : p - 1 + 1 = p := by omega
    have hmul := Nat.mul_le_mul_right (p-1) ih
    have hlo := Nat.mul_le_mul_left (m*p^m) (Nat.sub_le p 1)
    calc
      p^(m+1+1) = p^(m+1)*(p-1) + p^(m+1) := by
        rw [pow_succ p (m+1), ← Nat.mul_succ]
        exact congrArg (p^(m+1) * ·) hsplit.symm
      _ ≤ (p*(p-1)^m + m*p^m)*(p-1) + p^(m+1) := Nat.add_le_add_right hmul _
      _ = p*(p-1)^(m+1) + (m*p^m)*(p-1) + p^(m+1) := by rw [pow_succ (p-1)]; ring
      _ ≤ p*(p-1)^(m+1) + (m*p^m)*p + p^(m+1) := by omega
      _ = p*(p-1)^(m+1) + (m+1)*p^(m+1) := by rw [pow_succ p]; ring

/-- The scalar bound gives a finite prime loop whenever the prefix is deficient. -/
lemma prefixPrimeScalar {k s p m : ℕ} (hk : 0 < k) (hp : 2 ≤ p) (hm : 0 < m)
    (hu : 2*k*(p-1)^m < s*p^m) : p*(2*k-s) < 2*k*m := by
  by_cases hsk : s ≤ 2*k
  · have hb := Nat.mul_le_mul_left (2*k) (prefixBernoulli (by omega : 0 < p) m)
    have hscaled := Nat.mul_lt_mul_of_pos_left hu (by omega : 0 < p)
    have hsub := Nat.sub_add_cancel hsk
    have hsubst := congrArg (fun a : ℕ => a * p * p^m) hsub
    rw [pow_succ] at hb
    refine lt_of_mul_lt_mul_right (a := p^m) ?_ (Nat.zero_le _)
    nlinarith only [hb, hscaled, hsubst]
  · have hz : 2*k-s = 0 := by omega
    rw [hz, Nat.mul_zero]
    positivity

end OMA.WeirdSeven

/- A necessary size bound for a deficient cofactor after each prime is omitted. -/

namespace OMA.WeirdThirteen
open Finset

private lemma prod_lt_one_of_sum_lt_card {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hp : ∀ x ∈ t, 0 < f x) (hs : ∑ x ∈ t, f x < (t.card : ℝ)) :
    ∏ x ∈ t, f x < 1 := by
  have H := Finset.sum_le_sum (fun x hx => Real.log_le_sub_one_of_pos (hp x hx))
  rw [Finset.sum_sub_distrib] at H
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at H
  have HL : Real.log (∏ x ∈ t, f x) < 0 := by
    rw [Real.log_prod (fun x hx => (hp x hx).ne')]
    linarith
  by_contra! h
  exact HL.not_ge (Real.log_nonneg h)

lemma sizeOfOmissions (T : Finset ℕ) (A B : ℕ) (hc : 1 < T.card)
    (ha : 0 < A) (hb : 0 < B) (hp : ∀ p ∈ T, 0 < p)
    (conditions : ∀ q ∈ T, (A : ℝ) * (∑ p ∈ T.erase q, (p : ℝ)⁻¹) < B) :
    (A * (T.card-1))^T.card < B^T.card * ∏ p ∈ T, p := by
  let S : ℝ := ∑ p ∈ T, (p : ℝ)⁻¹
  let m : ℝ := T.card
  have mpos : 0 < m := by dsimp [m]; exact_mod_cast (show 0<T.card by omega)
  have mone : 1 < m := by dsimp [m]; exact_mod_cast hc
  have apos : (0:ℝ) < A := by exact_mod_cast ha
  have bpos : (0:ℝ) < B := by exact_mod_cast hb
  have e (q) (hq : q ∈ T) : (A : ℝ)*S-A*(q:ℝ)⁻¹ < B := by
    have H := T.sum_erase_add (fun p => (p:ℝ)⁻¹) hq
    have G := conditions q hq
    dsimp [S]
    rw [← H]
    linarith
  have g := Finset.sum_lt_sum_of_nonempty (show T.Nonempty from Finset.card_pos.mp (by omega)) e
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at g
  change m*((A:ℝ)*S)-A*S < m*B at g
  let z := (A:ℝ)*(m-1)/B
  have zpos : 0 < z := div_pos (mul_pos apos (by linarith)) bpos
  have recSum : z*S < m := by
    dsimp [z]
    rw [div_mul_eq_mul_div, div_lt_iff₀ bpos]
    linarith only [g]
  have good := prod_lt_one_of_sum_lt_card T (fun p => z/(p:ℝ))
    (fun p ph => div_pos zpos (by exact_mod_cast hp p ph)) (by simpa only [div_eq_mul_inv, ← Finset.mul_sum] using recSum)
  rw [Finset.prod_div_distrib, Finset.prod_const] at good
  have Ppos : 0 < ∏ p ∈ T, (p:ℝ) := Finset.prod_pos (fun p ph => by exact_mod_cast hp p ph)
  rw [div_lt_iff₀ Ppos,one_mul] at good
  dsimp [z] at good
  rw [div_pow, div_lt_iff₀ (pow_pos bpos _)] at good
  have hcast : ((T.card-1:ℕ):ℝ) = m-1 := by rw [Nat.cast_sub (show 1≤T.card by omega)]; simp [m]
  rw [mul_comm] at good
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  simpa only [hcast,mul_comm] using good

end OMA.WeirdThirteen

/- Lower bounds on the size of a primitive abundant multiple of a fixed divisor. -/

namespace OMA.WeirdThirteen

open Finset ArithmeticFunction

private lemma reciprocalEstimate (U : Finset ℕ) (pos : ∀ p ∈ U, 0<p) :
    1 + ∑ p ∈ U, (p:ℝ)⁻¹ ≤ ∏ p ∈ U, ((p:ℝ)+1)/p := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hn ih =>
    have pp : (0:ℝ)<p := by exact_mod_cast pos p (by simp)
    have h := ih (fun x hx => pos x (by simp [hx]))
    rw [Finset.sum_insert hn,Finset.prod_insert hn]
    have ep : (((p:ℝ)+1)/p)=1+(p:ℝ)⁻¹ := by field_simp
    rw [ep]
    have P : 0 ≤ ∑ q ∈ U, (q:ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have z := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+(p:ℝ)⁻¹ by positivity)
    nlinarith [mul_nonneg (inv_nonneg.mpr pp.le) P]

private lemma sigmaAtPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ,Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) hp

lemma primitiveSizeFilter {n b : ℕ} (hn : n≠0) (hb : b≠0) (bd : b∣n)
    (hc : b.primeFactors.card+1 < n.primeFactors.card)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    let m := n.primeFactors.card-b.primeFactors.card
    b * (sigma 1 b * (m-1))^m < n * (2*b-sigma 1 b)^m := by
  let T := n.primeFactors \ b.primeFactors
  have cardT : T.card=n.primeFactors.card-b.primeFactors.card :=
    Finset.card_sdiff_of_subset (Nat.primeFactors_mono bd hn)
  have hm : 1<T.card := by omega
  have inf (p) (h:p∈T) : p.Prime ∧ b.Coprime p := by
    obtain ⟨hpn,hnp⟩ := Finset.mem_sdiff.mp h
    have hp := Nat.prime_of_mem_primeFactors hpn
    exact ⟨hp,(hp.coprime_iff_not_dvd.mpr (fun hd => hnp (hp.mem_primeFactors hd hb))).symm⟩
  have hT : T ⊆ n.primeFactors := Finset.sdiff_subset
  have dprod : b * ∏ p ∈ T,p ∣ n := by
    apply (Nat.coprime_prod_right_iff.mpr fun p hp => (inf p hp).2).mul_dvd_of_dvd_of_dvd bd
    exact (Finset.prod_dvd_prod_of_subset T n.primeFactors id hT).trans n.prod_primeFactors_dvd
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dprod
  have bdef : sigma 1 b < 2*b := by
    have ne : b≠n := by rintro rfl; omega
    have h := prim b (Nat.mem_properDivisors.mpr ⟨bd,lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) bd) ne⟩)
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at h
    omega
  have positiveSig : 0 < sigma 1 b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have cert := sizeOfOmissions T (sigma 1 b) (2*b-sigma 1 b) hm positiveSig (by omega) (fun p hp => (inf p hp).1.pos) (by
    intro q hq
    let U := T.erase q
    have sub : U ⊆ T := Finset.erase_subset _ _
    have eqprod : (∏ p ∈ U,p)*q = ∏ p ∈ T,p := T.prod_erase_mul id hq
    have d : b*(∏ p ∈ U,p) ∣ n := by
      apply dvd_trans _ dprod
      rw [←eqprod,←Nat.mul_assoc]
      exact dvd_mul_right _ _
    have apos : 0 < b*∏ p ∈ U,p :=
      Nat.mul_pos (Nat.pos_of_ne_zero hb) (Finset.prod_pos (fun p hp => (inf p (sub hp)).1.pos))
    have less : b*(∏ p ∈ U,p) < n := by
      have lt := lt_mul_of_one_lt_right apos (inf q hq).1.one_lt
      rw [Nat.mul_assoc,eqprod] at lt
      exact lt.trans_le bound
    have xn := prim _ (Nat.mem_properDivisors.mpr ⟨d,less⟩)
    have sx : sigma 1 (b * ∏ p ∈ U,p) < 2*(b*∏ p ∈ U,p) := by
      rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at xn
      omega
    rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_prod_right_iff.mpr fun p hp => (inf p (sub hp)).2),
      isMultiplicative_sigma.map_prod_of_subset_primeFactors n U (sub.trans hT)] at sx
    have E : (∏ p ∈ U,sigma 1 p) = ∏ p ∈ U,(p+1) := Finset.prod_congr rfl (fun p hp => sigmaAtPrime (inf p (sub hp)).1)
    rw [E] at sx
    have xr : (sigma 1 b:ℝ)*(∏ p ∈ U,((p:ℝ)+1)) < 2*(b:ℝ)*(∏ p ∈ U,(p:ℝ)) := by
      have sx' := (Nat.cast_lt (α := ℝ)).mpr sx
      push_cast at sx'
      linarith only [sx']
    have pp : 0 < ∏ p ∈ U,(p:ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (inf p (sub hp)).1.pos)
    have rx := reciprocalEstimate U (fun p hp => (inf p (sub hp)).1.pos)
    rw [Finset.prod_div_distrib] at rx
    have bx : (sigma 1 b:ℝ) * ((∏ p ∈ U,((p:ℝ)+1))/(∏ p ∈ U,(p:ℝ))) < 2*(b:ℝ) := by
      rw [←mul_div_assoc, div_lt_iff₀ pp]
      exact xr
    have sxr := lt_of_le_of_lt (mul_le_mul_of_nonneg_left rx (Nat.cast_nonneg _)) bx
    change (sigma 1 b:ℝ) * (∑ p ∈ U,(p:ℝ)⁻¹) < ((2*b-sigma 1 b:ℕ):ℝ)
    rw [Nat.cast_sub bdef.le]
    push_cast
    linarith)
  dsimp only
  rw [← cardT]
  calc
    b * (sigma 1 b*(T.card-1))^T.card < b*((2*b-sigma 1 b)^T.card*∏ p ∈ T,p) :=
      Nat.mul_lt_mul_of_pos_left cert (Nat.pos_of_ne_zero hb)
    _ = (b*∏ p ∈ T,p)*(2*b-sigma 1 b)^T.card := by ac_rfl
    _ ≤ n*(2*b-sigma 1 b)^T.card := Nat.mul_le_mul_right _ bound

end OMA.WeirdThirteen

namespace OMA.WeirdThirteen
open OMA.WeirdSeven ArithmeticFunction

def sortedFactors (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map fun p => (p,n.factorization p)

structure Actual (n : ℕ) (fs : List (ℕ × ℕ)) : Prop where
  value : factValue fs = n
  valid : factValid fs = true
  sigma_eq : sigma 1 n = factSigma fs
  sorted : fs.Pairwise (fun a b => a.1 < b.1)
  factors : ∀ a ∈ fs, a.1.Prime ∧ Odd a.1 ∧ 0 < a.2
  card : fs.length = n.primeFactors.card
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma sortedFactors_actual {n : ℕ} (ho : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : Actual n (sortedFactors n) := by
  obtain ⟨val,valid,pos⟩ := factors_of_primeFactorsList ab.pos.ne' n.primeFactors.sort
    (Finset.sort_nodup ..) (by simp)
  refine ⟨val,valid,?_,?_,?_,by simp [sortedFactors],ab,prim⟩
  · exact (congrArg (sigma 1) val.symm).trans (sigmaFact _ valid)
  · simpa [sortedFactors, List.pairwise_map] using
      List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  · intro a ha
    obtain ⟨hp,he⟩ := pos a ha
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
    exact ⟨hp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (by simpa using hp')), he⟩

lemma thirteenFactorization {n : ℕ} (ho : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card=13) :
    ∃ e tail, sortedFactors n = (3,e)::tail ∧ tail.length=12 ∧ Actual n ((3,e)::tail) := by
  have f := sortedFactors_actual ho ab prim
  have hl := f.card.trans hc
  obtain ⟨⟨p,e⟩,tail,ht,hlen⟩ := List.length_eq_succ_iff.mp hl
  have eqf := ht.symm
  rw [eqf] at f
  have mem3 : (3,n.factorization 3) ∈ sortedFactors n := by
    apply List.mem_map.mpr
    exact ⟨3, by simpa using Nat.mem_primeFactors.mpr ⟨by decide, h3, ab.pos.ne'⟩, rfl⟩
  have hp := f.factors (p,e) (.head _)
  have hp2 := hp.1.two_le
  have hpo : Odd p := hp.2.1
  have head3 : p=3 := by
    rw [eqf] at mem3
    rcases List.mem_cons.mp mem3 with h | h
    · exact (congrArg Prod.fst h).symm
    · have lt := (List.pairwise_cons.mp f.sorted).1 _ h
      change p<3 at lt
      have opp := hpo.not_two_dvd_nat
      omega
  subst p
  exact ⟨e,tail,eqf,hlen,f⟩

lemma factSigma_append (xs ys : List (ℕ × ℕ)) :
    factSigma (xs++ys) = factSigma xs * factSigma ys := by
  induction xs with
  | nil => simp [factSigma]
  | cons a xs ih => obtain ⟨p,e⟩ := a; simp [factSigma,ih,Nat.mul_assoc]

lemma factorSupport {xs : List (ℕ × ℕ)} (hp : ∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) :
    (factValue xs).primeFactors = (xs.map Prod.fst).toFinset := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨pr,he⟩ := hp (p,e) (.head _)
    have htail := fun b hb => hp b (List.mem_cons_of_mem (p,e) hb)
    have ht := factValuePos (fun b hb => ⟨(htail b hb).1.two_le,(htail b hb).2⟩)
    rw [factValue, Nat.primeFactors_mul (pow_ne_zero _ pr.ne_zero) ht.ne',
      Nat.primeFactors_pow p (by exact Nat.ne_of_gt he), pr.primeFactors, ih htail]
    simp

lemma Actual.prefixAM {n : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hm : 1 < tail.length) :
    factValue pre * (factSigma pre * (tail.length-1)) ^ tail.length <
      n * (2*factValue pre-factSigma pre)^tail.length := by
  obtain ⟨hp,_,_⟩ := factValid_append_split f.valid
  have pp := factValue_pos_of_valid hp
  have hval := f.value
  rw [factValue_append_factors] at hval
  have dvd : factValue pre ∣ n := ⟨factValue tail,hval.symm⟩
  have hpairs := (List.pairwise_append.mp f.sorted).1
  have hd : (pre.map Prod.fst).Nodup := by
    apply List.Pairwise.imp (fun {a b : ℕ} => Nat.ne_of_lt)
    simpa [List.pairwise_map] using hpairs
  have hcard : (factValue pre).primeFactors.card = pre.length := by
    rw [factorSupport (fun a ha => by
      have h := f.factors a (List.mem_append_left _ ha)
      exact ⟨h.1,h.2.2⟩), List.toFinset_card_of_nodup hd,List.length_map]
  have htot := f.card
  rw [List.length_append] at htot
  have cut := primitiveSizeFilter f.abundant.pos.ne' pp.ne' dvd (by omega) f.primitive
  dsimp only at cut
  rwa [hcard,←htot,Nat.add_sub_cancel_left,sigmaFact pre hp] at cut

lemma Actual.prefixBounds {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n<cap) {p : ℕ} (hp : 2 ≤ p) (hfloor : ∀ a ∈ tail, p ≤ a.1) :
    factValue pre*p^tail.length < cap ∧
      2*factValue pre*(p-1)^tail.length < factSigma pre*p^tail.length := by
  have hval := f.value
  rw [factValue_append_factors] at hval
  apply prefixCut hp (fun a ha => ⟨hfloor a ha,(f.factors a (List.mem_append_right _ ha)).2.2⟩) (hval ▸ hc)
  have hs := f.sigma_eq
  rw [factSigma_append] at hs
  rw [hval,← hs, sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have ab := f.abundant
  unfold Nat.Abundant at ab
  omega

/-- The atlas may end before the largest actual factor. -/
lemma atlasLowerMatch {atlas : List ℕ} {tail : List (ℕ × ℕ)}
    (ha : atlas.Pairwise (· < ·)) (ht : tail.Pairwise (fun a b => a.1 < b.1))
    (hlen : tail.length ≤ atlas.length)
    (hcover : ∀ a ∈ tail, a.1 ∈ atlas ∨ ∀ p ∈ atlas, p ≤ a.1) :
    List.Forall₂ (fun p a => p ≤ a.1) (atlas.take tail.length) tail := by
  induction tail generalizing atlas with
  | nil => simp
  | cons a tail ih =>
    cases atlas with
    | nil => simp at hlen
    | cons p ps =>
      have ha' := List.pairwise_cons.mp ha
      have ht' := List.pairwise_cons.mp ht
      have ple : p ≤ a.1 := by
        rcases hcover a (.head _) with h | h
        · rcases List.mem_cons.mp h with e | m
          · exact e.ge
          · exact (ha'.1 _ m).le
        · exact h p (.head _)
      simp only [List.length_cons,List.take_succ_cons]
      refine .cons ple ?_
      apply ih ha'.2 ht'.2 (by simpa using hlen)
      intro b mb
      rcases hcover b (.tail _ mb) with h | h
      · left
        rcases List.mem_cons.mp h with eq | mem
        · have blt := ht'.1 b mb
          omega
        · exact mem
      · exact Or.inr fun q mq => h q (.tail _ mq)

lemma matchedFloors {ls : List ℕ} {t : List (ℕ × ℕ)}
    (match' : ls.Forall₂ (fun p a => p ≤ a.1) t) (hp : ∀ p∈ls, 2 ≤ p) :
    ls.prod ≤ (t.map Prod.fst).prod ∧
    (ls.map (·-1)).prod * (t.map Prod.fst).prod ≤
      ls.prod * (t.map (fun a => a.1-1)).prod := by
  induction match' with
  | nil => simp
  | @cons p a ls t h _ ih =>
    obtain ⟨lo,ratio⟩ := ih (fun q mq => hp q (.tail _ mq))
    have p2 := hp p (.head _)
    have step : (p-1)*a.1 ≤ p*(a.1-1) := by
      have q1 : a.1-1+1=a.1 := by omega
      have p1 : p-1+1=p := by omega
      nlinarith only [h, congrArg (· * a.1) p1, congrArg (p * ·) q1]
    refine ⟨Nat.mul_le_mul h lo, ?_⟩
    simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_comm,mul_left_comm]
      using Nat.mul_le_mul step ratio

lemma Actual.prefixMatched {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n < cap) {floors : List ℕ}
    (mt : floors.Forall₂ (fun p a => p ≤ a.1) tail) (hp : ∀ p∈floors, 2 ≤ p) :
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (·-1)).prod < factSigma pre * floors.prod := by
  obtain ⟨low,ratio⟩ := matchedFloors mt hp
  have pos : ∀ a∈tail, 2 ≤ a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    have h := f.factors a (List.mem_append_right _ ha)
    exact ⟨h.1.two_le,h.2.2⟩
  have val := f.value
  rw [factValue_append_factors] at val
  have hs := f.sigma_eq
  rw [factSigma_append] at hs
  have ab : 2*(factValue pre * factValue tail) < factSigma pre * factSigma tail := by
    rw [val,←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have a := f.abundant
    unfold Nat.Abundant at a
    omega
  refine ⟨(Nat.mul_le_mul_left _ (low.trans (minProdLe pos))).trans_lt (val.trans_lt hc), ?_⟩
  have cut := upperForTrace pos ab
  have poss : 0 < (floors.map (·-1)).prod := by
    apply List.prod_pos
    intro q hq
    obtain ⟨p,lp,rfl⟩ := List.mem_map.mp hq
    have h := hp p lp
    omega
  have h₁ := Nat.mul_lt_mul_of_pos_right cut poss
  have h₂ := Nat.mul_le_mul_left (factSigma pre) ratio
  apply lt_of_mul_lt_mul_right (a := (tail.map fun a => a.1-1).prod) _ (Nat.zero_le _)
  calc
    _ = (2*factValue pre*(tail.map fun a => a.1-1).prod) * (floors.map (·-1)).prod := by ac_rfl
    _ < _ := h₁
    _ = factSigma pre * ((floors.map (·-1)).prod * (tail.map Prod.fst).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

lemma Actual.prefixAtlas {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n < cap) {atlas : List ℕ}
    (sorted : atlas.Pairwise (· < ·)) (hlen : tail.length ≤ atlas.length)
    (hprime : ∀ p ∈ atlas, 2 ≤ p)
    (hcover : ∀ a ∈ tail, a.1 ∈ atlas ∨ ∀ p ∈ atlas, p ≤ a.1) :
    let floors := atlas.take tail.length
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (·-1)).prod < factSigma pre * floors.prod := by
  exact f.prefixMatched hc
    (atlasLowerMatch sorted (List.pairwise_append.mp f.sorted).2.1 hlen hcover)
    (fun p h => hprime p (List.mem_of_mem_take h))

lemma Actual.deficientPrefix {n : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (ht : tail ≠ []) : factSigma pre < 2 * factValue pre :=
  prefixSigmaLt f.value f.valid (fun a ha => (f.factors a (List.mem_append_right _ ha)).2.2) ht f.primitive

lemma Actual.partialDvd {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    factValue pre * p^u ∣ n := by
  refine ⟨p^(e-u)*factValue tail, ?_⟩
  have h := f.value.symm
  rw [factValue_append_factors,factValue] at h
  have he : p^e = p^u*p^(e-u) := by rw [←pow_add, Nat.add_sub_of_le hu]
  rw [h,he]
  ac_rfl

lemma Actual.deficientPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u < e) :
    sigma 1 (factValue pre*p^u) < 2*(factValue pre*p^u) := by
  obtain ⟨pv,tv,_⟩ := factValid_append_split f.valid
  have kp := factValue_pos_of_valid pv
  have pp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1.one_lt
  have tv' := (factValid_append_split (xs := [(p,e)]) (ys:=tail) tv).2.1
  have tpos := factValue_pos_of_valid tv'
  have hl := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right pp hu) kp
  have hval := f.value
  rw [factValue_append_factors,factValue,←Nat.mul_assoc] at hval
  have hl' : factValue pre*p^u < n :=
    hl.trans_le ((Nat.le_mul_of_pos_right _ tpos).trans_eq hval)
  have pr := f.primitive _ (Nat.mem_properDivisors.mpr ⟨f.partialDvd hu.le,hl'⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at pr
  omega

lemma Actual.sigmaPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    sigma 1 (factValue pre*p^u) = factSigma pre * geom p u := by
  obtain ⟨pv,_,cp⟩ := factValid_append_split f.valid
  have hp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1
  have dvd : p^u ∣ factValue ((p,e)::tail) :=
    (pow_dvd_pow p hu).trans (dvd_mul_right _ _)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.of_dvd_right dvd),
    sigmaFact pre pv,sigma_one_apply_prime_pow hp,geom]

lemma Actual.partialBounds {n cap p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hc : n < cap) (hu : u ≤ e)
    (proper : u < e ∨ tail ≠ []) :
    factValue pre*p^u < cap ∧ factSigma pre * geom p u < 2*(factValue pre*p^u) := by
  refine ⟨(Nat.le_of_dvd f.abundant.pos (f.partialDvd hu)).trans_lt hc, ?_⟩
  rcases lt_or_eq_of_le hu with h | rfl
  · rw [←f.sigmaPartial hu]
    exact f.deficientPartial h
  · have fpre : Actual n ((pre ++ [(p,u)])++tail) := by simpa using f
    have cut := fpre.deficientPrefix (by simpa using proper)
    simpa [factSigma_append,factValue_append_factors,factValue,factSigma] using cut

end OMA.WeirdThirteen

namespace OMA.WeirdSeven.H3

structure Atlas (lo sentinel : ℕ) (ps : List ℕ) : Prop where
  le_sentinel : lo ≤ sentinel
  complete : ∀ p : ℕ, p.Prime → lo ≤ p → p < sentinel → p ∈ ps
  sorted : ps.Pairwise (· < ·)
  bounds : ∀ p ∈ ps, lo ≤ p ∧ p < sentinel

lemma Atlas.tail {lo sentinel x : ℕ} {ps : List ℕ} (h : Atlas lo sentinel (x::ps)) :
    Atlas (x+1) sentinel ps := by
  refine ⟨(h.bounds x (by simp)).2, ?_, (List.pairwise_cons.mp h.sorted).2, ?_⟩
  · intro q hq hlt hhi
    have hx := (h.bounds x (by simp)).1
    rcases List.mem_cons.mp (h.complete q hq (by omega) hhi) with eq | mem
    · omega
    · exact mem
  · intro y hy
    exact ⟨(List.pairwise_cons.mp h.sorted).1 y hy,
      (h.bounds y (List.mem_cons_of_mem _ hy)).2⟩

lemma Atlas.head_le {lo sentinel q : ℕ} {ps : List ℕ} (h : Atlas lo sentinel ps)
    (prime : q.Prime) (low : lo ≤ q) : ps.headD sentinel ≤ q := by
  by_cases high : sentinel ≤ q
  · cases ps with
    | nil => exact high
    | cons x ps => exact le_trans (h.bounds x (by simp)).2.le high
  · have mem := h.complete q prime low (by omega)
    cases ps with
    | nil => simp at mem
    | cons x ps =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.sorted).1 _ mem).le

lemma eachPrime_sound {L k s r sentinel lo p : ℕ} {ps : List ℕ}
    {next : ℕ → ℕ → ℕ → List ℕ → Bool} (hA : Atlas lo sentinel ps)
    (prime : p.Prime) (lp : lo ≤ p)
    (live : ∀ a, lo ≤ a → a ≤ p → excluded k s a (r+1) = false)
    (ok : eachPrime L k s r sentinel next ps = true) :
    ∃ post : List ℕ, Atlas (p+1) sentinel post ∧
      eachPower k s p (post.headD sentinel) r
        (fun x y => scalarRange L k s p p && next x y (post.headD sentinel) post) 16 1 1 = true := by
  induction ps generalizing lo with
  | nil =>
    have hi : sentinel ≤ p := by
      by_contra! h; have m := hA.complete p prime lp h; simp at m
    exact False.elim (by
      have c := live sentinel hA.le_sentinel hi
      change excluded k s sentinel (r+1) = true at ok
      simp_all)
  | cons x ps ih =>
    have hxlo := (hA.bounds x (by simp)).1
    have hxp : x ≤ p := hA.head_le prime lp
    have hfalse := live x hxlo hxp
    simp only [eachPrime, hfalse, Bool.false_eq_true, if_false, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le hxp with eq | hlt
    · subst p
      exact ⟨ps, hA.tail, ok.1⟩
    · exact ih hA.tail (by omega) (fun a la ap => live a (by omega) ap) ok.2

end OMA.WeirdSeven.H3

open OMA.WeirdSeven.H3
namespace OMA.WeirdThirteen

private def sixFactorial : ℕ := 12696403353658275925965100847566516959580321051449436762275840000000000000

private lemma sixFactorial_eq : sixFactorial = Nat.factorial 55 := by decide +kernel

/-- Above 55, every composite below 1300 has a common factor with 55!. -/
private def sixPrimeTest (n : ℕ) : Bool :=
  if n ≤ 55 then decide n.Prime else n.gcd sixFactorial == 1

private lemma sixPrimeTest_iff {n : ℕ} (hi : n < 1300) :
    sixPrimeTest n = true ↔ n.Prime := by
  by_cases h : n ≤ 55
  · simp [sixPrimeTest, h]
  simp only [sixPrimeTest, h, if_false, beq_iff_eq, sixFactorial_eq]
  change n.Coprime (Nat.factorial 55) ↔ n.Prime
  constructor
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hsmall : n.minFac ≤ 55 := by
      by_contra! hl
      have hb := Nat.pow_le_pow_left hl 2
      norm_num at hb
      omega
    exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.minFac_dvd n))
      (hp.dvd_factorial.mpr hsmall)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))


def primeAtlas : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma primeAtlas_eq : primeAtlas =
    (List.range' 4 1296).filter sixPrimeTest := by decide +kernel

lemma primeAtlasFull : Atlas 4 1300 primeAtlas := by
  rw [primeAtlas_eq]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro p hp hl hh
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl, hh⟩, (sixPrimeTest_iff hh).mpr hp⟩
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1


end OMA.WeirdThirteen

namespace OMA.WeirdThirteen
open OMA.WeirdSeven OMA.WeirdSeven.H3

private def floorList (v : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m+1, [] => List.replicate (m+1) v
  | m+1, p::ps => p::floorList v m ps

private lemma minRest_eq (v m : ℕ) (ps : List ℕ) :
    minRest13 v m ps = ((floorList v m ps).prod, ((floorList v m ps).map (·-1)).prod) := by
  induction m generalizing ps with
  | zero => simp [floorList,minRest13]
  | succ m ih =>
    cases ps with
    | nil => simp [floorList,minRest13]
    | cons p ps => simp [floorList,minRest13,ih]

private lemma floorList_nil (v m : ℕ) : floorList v m [] = List.replicate m v := by
  cases m  <;> rfl

private lemma paddedMatch {lo v : ℕ} {ps : List ℕ} {t : List (ℕ×ℕ)}
    (A : Atlas lo v ps) (hl : 2  ≤  lo) (st : t.Pairwise (fun a b => a.1  <  b.1))
    (pr : ∀ a∈t, a.1.Prime ∧ lo  ≤  a.1) :
    (floorList v t.length ps).Forall₂ (fun p a => p  ≤  a.1) t ∧
      ∀ p ∈ floorList v t.length ps, 2  ≤  p := by
  induction t generalizing lo ps with
  | nil => simp [floorList]
  | cons a t ih =>
    obtain ⟨ap,low⟩ := pr a (.head _)
    have h := A.head_le ap low
    have st' := List.pairwise_cons.mp st
    cases ps with
    | nil =>
      have h' := ih A hl st'.2 (fun b mb => pr b (.tail _ mb))
      rw [floorList_nil] at h' ⊢
      simp only [List.length_cons,List.replicate_succ]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans A.le_sentinel) (h'.2 p)⟩
    | cons q qs =>
      have qlo := (A.bounds q (.head _)).1
      change q  ≤  a.1 at h
      have h' := ih A.tail (by omega) st'.2 (fun b mb =>
        ⟨(pr b (.tail _ mb)).1, by have := st'.1 b mb; omega⟩)
      simp only [List.length_cons,floorList]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans qlo) (h'.2 p)⟩

lemma Actual.minRestBounds {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    let z := minRest13 v tail.length ps
    factValue pre*z.1  <  10^21 ∧ 2*factValue pre*z.2  <  factSigma pre*z.1 := by
  let st := (List.pairwise_append.mp f.sorted).2.1
  obtain ⟨mt,hp⟩ := paddedMatch A low st (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  simpa only [minRest_eq] using f.prefixMatched cap mt hp

lemma Actual.minRest_le {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo ≤ a.1) :
    (minRest13 v tail.length ps).1 ≤ factValue tail := by
  obtain ⟨mt,hp⟩ := paddedMatch A low (List.pairwise_append.mp f.sorted).2.1 (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  rw [minRest_eq]
  apply (matchedFloors mt hp).1.trans
  apply minProdLe
  intro a ha
  have h := f.factors a (List.mem_append_right _ ha)
  exact ⟨h.1.two_le, h.2.2⟩

lemma Actual.cut13_false {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    cut13 (factValue pre) (factSigma pre) (minRest13 v tail.length ps).1
      (minRest13 v tail.length ps).2 = false := by
  obtain ⟨h₁,h₂⟩ := f.minRestBounds cap A low floors
  simp only [cut13, decide_eq_false_iff_not]
  omega

private lemma geom_succ12 (p k : ℕ) : geom p (k+1) = geom p k * p + 1 := by
  unfold geom
  rw [geom_sum_succ,Nat.mul_comm p]

private lemma powers13_extract {k s p u fuel done target : ℕ} {step : ℕ→ℕ→ℕ→Bool}
    (gt : done < target) (hmax : target ≤ done+fuel)
    (live : ∀ i, done < i → i ≤ target → k*p^i*u < 10^21 ∧ s*geom p i < 2*(k*p^i))
    (ok : powers13 k s p u step fuel done (p^done) (geom p done)=true) :
    step target (k*p^target) (s*geom p target)=true := by
  induction fuel generalizing done with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cap,defi⟩ := live (done+1) (by omega) (by omega)
    have pass : ¬(10^21 ≤ k*p^(done+1)*u ∨ 2*(k*p^(done+1)) ≤ s*geom p (done+1)) := by omega
    rw [powers13,←pow_succ,←geom_succ12,if_neg pass,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show done+1 ≤ target by omega) with eq | lt
    · exact eq ▸ ok.1
    · exact ih lt (by omega) (fun i h => live i (by omega)) ok.2

private lemma exp_lt_49 {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) : e < 49 := by
  have h := f.factors (p,e) (List.mem_append_right _ (.head _))
  have p2 : 2 ≤ p := h.1.two_le
  have odd : ¬2∣p := h.2.1.not_two_dvd_nat
  have p3 : 3 ≤ p := by omega
  have vp := factValue_pos_of_valid (factValid_append_split f.valid).1
  have vd := Nat.le_of_dvd f.abundant.pos (f.partialDvd (u:=e) le_rfl)
  by_contra! he
  have low : 3^49  ≤  p^e := (Nat.pow_le_pow_left p3 _).trans (Nat.pow_le_pow_right (by omega) he)
  have up := Nat.le_mul_of_pos_left (p^e) vp
  have huge : 10^21  ≤  3^49 := by decide
  omega

lemma Actual.primes13_extract {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) (nonempty : tail ≠ [])
    {lo v : ℕ} {ps : List ℕ} (A : Atlas lo v ps) (low : 2 ≤ lo) (lp : lo ≤ p)
    {step : ℕ→ℕ→ℕ→ℕ→List ℕ→Bool}
    (ok : primes13 v tail.length (factValue pre) (factSigma pre) step ps = true) :
    ∃ post, Atlas (p+1) v post ∧
      step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true := by
  have fpd := f.factors (p,e) (List.mem_append_right _ (.head _))
  have sorted := (List.pairwise_append.mp f.sorted).2.1
  have larger := (List.pairwise_cons.mp sorted).1
  have lt49 := exp_lt_49 f cap
  induction ps generalizing lo with
  | nil =>
    have no := f.cut13_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    exact False.elim (Bool.noConfusion (ok.symm.trans no))
  | cons q qs ih =>
    have qlo := (A.bounds q (.head _)).1
    have qp : q ≤ p := A.head_le fpd.1 lp
    have no := f.cut13_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change cut13 _ _ (q*(minRest13 v tail.length qs).1) ((q-1)*(minRest13 v tail.length qs).2) = false at no
    simp only [primes13,no,Bool.false_or,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le qp with rfl | lt
    · refine ⟨qs,A.tail,?_⟩
      have fs : Actual n ((pre ++ [(q,e)])++tail) := by simpa using f
      have capq := (fs.minRestBounds cap A.tail (by omega) (fun a ha => larger a ha)).1
      simp only [factValue_append_factors,factValue,mul_one] at capq
      have live (i : ℕ) (_hi : 0 < i) (hie : i ≤ e) :
          factValue pre*q^i*(minRest13 v tail.length qs).1  <  10^21 ∧
          factSigma pre*geom q i  <  2*(factValue pre*q^i) := by
        refine ⟨?_, (f.partialBounds cap hie (Or.inr nonempty)).2⟩
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hie))).trans_lt capq
      apply powers13_extract (step:=fun i x y => step q i x y qs) (done:=0) (fuel:=48) fpd.2.2 (by omega) live
      simpa [geom] using ok.1
    · exact ih A.tail (by omega) (by omega) ok.2

lemma Actual.initialExponent {n e : ℕ} {tail : List (ℕ×ℕ)}
    (f : Actual n ((3,e)::tail)) (cap : n < 10^21) (hlen : tail.length = 12) :
    1 ≤ e ∧ e ≤ 11 := by
  have fe : Actual n ([(3,e)]++tail) := f
  have low (a) (ha : a ∈ tail) : 4 ≤ a.1 := (List.pairwise_cons.mp f.sorted).1 a ha
  obtain ⟨h,_⟩ := fe.minRestBounds cap primeAtlasFull (by decide) low
  have he := (f.factors (3,e) (.head _)).2.2
  refine ⟨he,?_⟩
  rw [hlen] at h
  have value : (minRest13 1300 12 primeAtlas).1 = 2180460221945005 := by decide
  simp only [factValue,Nat.mul_one,value] at h
  by_contra! hbig
  have pow : 3^12 ≤ 3^e := Nat.pow_le_pow_right (by decide) hbig
  omega

end OMA.WeirdThirteen

open ArithmeticFunction

namespace OMA.WeirdThirteen

open OMA.WeirdSeven

private lemma tailFloor {fs : List (ℕ × ℕ)} {b : ℕ}
    (h : ∀ a ∈ fs, b ≤ a.1 ∧ 0 < a.1 ∧ 1 ≤ a.2) : b^fs.length ≤ factValue fs := by
  induction fs with
  | nil => simp [factValue]
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hb,hp,he⟩ := h _ (.head _)
    change b ≤ p at hb
    change 0 < p at hp
    change 1 ≤ e at he
    have hpow : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp he
    simpa only [List.length_cons, factValue, pow_succ'] using
      Nat.mul_le_mul (hb.trans hpow) (ih fun a ha => h a (.tail _ ha))

private lemma widthMult {a v z L : ℕ} (h : a+2*L ≤ v+1) (hl : 1 ≤ L) (hz : 0 < z) :
    z*a+2*L ≤ z*v+1 := by
  have hm := Nat.mul_le_mul_left z (show a+(2*L-1) ≤ v by omega)
  have hw := Nat.le_mul_of_pos_left (2*L-1) hz
  rw [Nat.mul_add] at hm
  omega

private lemma uniformProperSum (k : ℕ) :
    sigma 1 k = k.properDivisors.sum id + k := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

/-- Each appended power increases the admissible next-prime bound Q by that
same power. The fixed M pays for each remaining slot in the size test. -/
lemma tailCoverUniform {fs : List (ℕ × ℕ)} {k b L Q M cap : ℕ}
    (hk : 0 < k) (hL : 1 ≤ L) (hMQ : M ≤ Q) (hMb : M ≤ b*b)
    (hv : factValid fs = true) (hc : k.Coprime (factValue fs))
    (bounds : ∀ a ∈ fs, b ≤ a.1 ∧ 1 ≤ a.2)
    (hsort : fs.Pairwise (fun u v => u.1 ≤ v.1))
    (hfit : k*factValue fs < cap) (hcut : cap ≤ k*Q*M^(fs.length-1))
    (hS : 2*L ≤ k.properDivisors.sum id)
    (small : Q*L+2*L ≤ k.properDivisors.sum id+1)
    (large : k+2*L ≤ b*k.properDivisors.sum id+1)
    (base : Cover k.properDivisors L (k.properDivisors.sum id-L)) :
    Cover (k*factValue fs).properDivisors L ((k*factValue fs).properDivisors.sum id-L) := by
  induction fs generalizing k Q with
  | nil => simpa [factValue] using base
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hp,hpt⟩ := hv.1
    obtain ⟨hbp,he⟩ := bounds _ (.head _)
    change b ≤ p at hbp
    change 1 ≤ e at he
    have zp := pow_pos hp.pos e
    have pz : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos he
    have bz := hbp.trans pz
    have hrest (a) (ha : a∈t) := bounds a (.tail _ ha)
    rw [factValue] at hfit hc ⊢
    rw [← Nat.mul_assoc] at hfit ⊢
    have hpair := List.pairwise_cons.mp hsort
    have hck := Nat.coprime_mul_iff_right.mp hc
    have hcp := (Nat.coprime_pow_left_iff (by omega : 0 < e) _ _).mp hck.1.symm
    have hcap : cap ≤ k*Q*M^t.length := by simpa using hcut
    have hpQ : p ≤ Q := by
      by_contra! bad
      have htail : M^t.length ≤ factValue t := by
        apply tailFloor
        intro a ha
        have low := hpair.1 a ha
        change p ≤ a.1 at low
        exact ⟨(hMQ.trans bad.le).trans low, hp.pos.trans_le low, (hrest a ha).2⟩
      have hbad : k*Q*M^t.length ≤ k*p^e*factValue t :=
        Nat.mul_le_mul (Nat.mul_le_mul_left k (bad.le.trans pz)) htail
      omega
    have grow := coverPrimePowerScalar (e:=e) hp hk hcp (uniformProperSum k) hL hS base
      (by have := Nat.mul_le_mul_right L hpQ; omega)
      (by have := Nat.mul_le_mul_right (k.properDivisors.sum id) hbp; omega)
    rw [uniformProperSum (k*p^e), Nat.add_sub_cancel] at grow
    by_cases ht : t = []
    · subst t
      simpa [factValue] using grow
    have hlen : 0 < t.length := List.length_pos_iff.mpr ht
    have hsc : p^e*(k.properDivisors.sum id) ≤ (k*p^e).properDivisors.sum id := by
      simpa only [Nat.mul_comm (p^e) k] using scaledProperSum (m:=k) zp
    have hmass := (Nat.le_mul_of_pos_left (k.properDivisors.sum id) zp).trans hsc
    have mzz : M ≤ p^e*p^e := hMb.trans (Nat.mul_le_mul bz bz)
    apply ih (Q := p^e*Q) (Nat.mul_pos hk zp) (hMQ.trans (Nat.le_mul_of_pos_left Q zp))
      hv.2 (Nat.coprime_mul_iff_left.mpr ⟨hck.2, hpt.pow_left e⟩) hrest hpair.2 hfit
      _ (hS.trans hmass) _ _ grow
    · calc
        cap ≤ k*Q*(M^(t.length-1)*M) := by rwa [← pow_succ, Nat.sub_add_cancel hlen]
        _ ≤ k*Q*(M^(t.length-1)*(p^e*p^e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ mzz)
        _ = _ := by ring
    · have w := widthMult small hL zp
      rw [← Nat.mul_assoc] at w
      omega
    · have w := widthMult large hL zp
      have v := Nat.mul_le_mul_left b hsc
      rw [Nat.mul_left_comm b] at v
      rw [Nat.mul_comm (p^e) k] at w
      omega

/-- A covered complete factorization is pseudoperfect when the excess is a
positive multiple of the seed's common divisor. -/
lemma pseudoOfTailCover {k u L : ℕ} (hk : 0 < k) (hu : 0 < u) (hc : k.Coprime u)
    (hLk : L ≤ k) (hgcd : L ≤ Nat.gcd (2*k) (sigma 1 k))
    (hab : 2*(k*u) < sigma 1 (k*u))
    (cover : Cover (k*u).properDivisors L ((k*u).properDivisors.sum id - L)) :
    (k*u).Pseudoperfect := by
  have hd₁ : Nat.gcd (2*k) (sigma 1 k) ∣ sigma 1 (k*u) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have hd₂ : Nat.gcd (2*k) (sigma 1 k) ∣ 2*(k*u) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
  have hE := hgcd.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (Nat.dvd_sub hd₁ hd₂))
  rw [uniformProperSum (k*u)] at hE hab
  obtain ⟨T,hT,hv⟩ := cover (k*u) (hLk.trans (Nat.le_mul_of_pos_right _ hu)) (by omega)
  exact ⟨Nat.mul_pos hk hu, T, hT, hv⟩

end OMA.WeirdThirteen

open ArithmeticFunction OMA.WeirdSeven

namespace OMA.WeirdThirteen

/-- Every positive multiple of G below L occurs as a subset sum at the seed. -/
def SmallMultiples (k L G : ℕ) : Prop :=
  ∀ E, 0 < E → E < L → G ∣ E → ∃ T ⊆ k.properDivisors, T.sum id = E

lemma SmallMultiples.of_le {k L G : ℕ} (h : L ≤ G) : SmallMultiples k L G := by
  intro E hp hl hd
  exact False.elim (by have := Nat.le_of_dvd hp hd; omega)

private lemma properMono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro x hx
  obtain ⟨hd, hl⟩ := Nat.mem_properDivisors.mp hx
  exact Nat.mem_properDivisors.mpr ⟨hd.trans h, hl.trans_le (Nat.le_of_dvd hn h)⟩

lemma SmallMultiples.promote {m k L G H : ℕ} (h : SmallMultiples m L G)
    (hm : m ∣ k) (hk : 0 < k) (hg : G ∣ H) : SmallMultiples k L H := by
  intro E hp hl hd
  obtain ⟨T, hs, he⟩ := h E hp hl (hg.trans hd)
  exact ⟨T, hs.trans (properMono hm hk), he⟩

/-- The low excess witness supplements the middle cover without any restriction on G. -/
lemma pseudoOfSmallMultiples {k n L G : ℕ} (hn : 0 < n) (hkn : k ∣ n)
    (hl : L ≤ n) (hab : 2*n < sigma 1 n)
    (hmod : G ∣ sigma 1 n - 2*n)
    (low : SmallMultiples k L G)
    (cover : Cover n.properDivisors L (n.properDivisors.sum id - L)) :
    n.Pseudoperfect := by
  let E := sigma 1 n - 2*n
  have sig : sigma 1 n = 2*n+E := by dsimp [E]; omega
  by_cases he : E < L
  · obtain ⟨T,hT,hv⟩ := low E (Nat.sub_pos_of_lt hab) he hmod
    apply pseudoOfExcessCover (D := k.properDivisors) (L := E) (H := E) hn
      (properMono hkn hn) _ sig le_rfl le_rfl
    intro z hz hz'
    exact ⟨T, hT, by omega⟩
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at sig
    change n.properDivisors.sum id + n = 2*n + E at sig
    obtain ⟨T,hT,hv⟩ := cover n hl (by omega)
    exact ⟨hn,T,hT,hv⟩

/-- Factors known to divide the cofactor u and its divisor sum can both
strengthen the modulus. Set both to 1 to recover gcd(2*k, sigma 1 k). -/
lemma pseudoOfTailCoverWithProfile {k u L A B : ℕ}
    (hk : 0 < k) (hu : 0 < u) (hc : k.Coprime u) (hl : L ≤ k)
    (hA : A ∣ u) (hB : B ∣ sigma 1 u)
    (hab : 2*(k*u) < sigma 1 (k*u))
    (low : SmallMultiples k L (Nat.gcd (2*k*A) (sigma 1 k*B)))
    (cover : Cover (k*u).properDivisors L ((k*u).properDivisors.sum id-L)) :
    (k*u).Pseudoperfect := by
  let G := Nat.gcd (2*k*A) (sigma 1 k*B)
  have hd : G ∣ sigma 1 (k*u) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    exact (Nat.gcd_dvd_right ..).trans (Nat.mul_dvd_mul dvd_rfl hB)
  have hn : G ∣ 2*(k*u) := by
    rw [← Nat.mul_assoc]
    exact (Nat.gcd_dvd_left ..).trans (Nat.mul_dvd_mul dvd_rfl hA)
  exact pseudoOfSmallMultiples (Nat.mul_pos hk hu) (dvd_mul_right _ _)
    (hl.trans (Nat.le_mul_of_pos_right k hu)) hab (Nat.dvd_sub hd hn) low cover

/-- The bit at index E records a subset sum E. Only indices below L are retained. -/
def lowSubsetBits (L : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let bits := lowSubsetBits L ds
    if L ≤ d then bits else (bits ||| (bits <<< d)) % (2^L)

private lemma lowSubsetBits_sound {ds : List ℕ} {L z : ℕ} (hd : ds.Nodup)
    (hz : (lowSubsetBits L ds).testBit z = true) : ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, Finset.empty_subset _, by simp [he]⟩
  | cons d ds ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hd
    have old (h : (lowSubsetBits L ds).testBit z = true) : ∃ T ⊆ (d::ds).toFinset, T.sum id = z := by
      obtain ⟨T,hT,hv⟩ := ih hnd h
      exact ⟨T,hT.trans (by simp),hv⟩
    rw [lowSubsetBits] at hz
    split at hz
    · exact old hz
    · simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hz
      rcases hz.2 with h | ⟨hle,h⟩
      · exact old h
      · obtain ⟨T,hT,hv⟩ := ih hnd h
        have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hT h))
        refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hT, ?_⟩
        rw [Finset.sum_insert hf, id_eq, hv]
        omega

def smallMultiplesOK (L G bits : ℕ) : Bool :=
  (List.range L).all (fun E => E == 0 || E%G != 0 || bits.testBit E)

lemma smallMultiplesOK_sound {k L G : ℕ} {ds : List ℕ}
    (hd : ds.Nodup) (hs : ds.toFinset ⊆ k.properDivisors)
    (ok : smallMultiplesOK L G (lowSubsetBits L ds) = true) :
    SmallMultiples k L G := by
  intro E hp hL hG
  have h := List.all_eq_true.mp ok E (List.mem_range.mpr hL)
  have bit : (lowSubsetBits L ds).testBit E = true := by simpa [hp.ne', Nat.mod_eq_zero_of_dvd hG] using h
  obtain ⟨T,hT,hv⟩ := lowSubsetBits_sound hd bit
  exact ⟨T,hT.trans hs,hv⟩

private lemma lowGeomSucc (p i : ℕ) : geom p (i+1) = geom p i*p + 1 := by
  unfold geom
  rw [geom_sum_succ, Nat.mul_comm p]

/-- A tail prime in residue class -1 with odd exponent contributes its successor
to the divisor sum, including every small prime factor of that successor. -/
lemma succDvdGeomOdd {p e : ℕ} (he : Odd e) : p+1 ∣ geom p e := by
  obtain ⟨j, rfl⟩ := he
  induction j with
  | zero => simp [geom, Finset.sum_range_succ, Nat.add_comm]
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1+1)+1 by omega, lowGeomSucc, lowGeomSucc]
    rw [show (geom p (2*j+1)*p+1)*p+1 = geom p (2*j+1)*(p*p)+(p+1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

lemma sigmaTailOddFactor {fs : List (ℕ×ℕ)} {p e B : ℕ} (hv : factValid fs = true)
    (hm : (p,e) ∈ fs) (he : Odd e) (hB : B ∣ p+1) : B ∣ sigma 1 (factValue fs) := by
  rw [sigmaFact fs hv]
  have h := hB.trans (succDvdGeomOdd he)
  clear hv
  induction fs with
  | nil => simp at hm
  | cons a t ih =>
    obtain ⟨q,f⟩ := a
    rcases List.mem_cons.mp hm with ha | hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (ih hm) _

end OMA.WeirdThirteen

/- Detect empty intervals for the remaining factor product at small abundance excess. -/

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

def hasMultiple (g m : ℕ) (v : ℤ) (e low high : ℕ) : Bool :=
  let t := (e:ℤ)*v
  decide (((g:ℤ)*low+t-1)/(m:ℤ) < ((g:ℤ)*high+t)/(m:ℤ))

lemma hasMultiple_of_dvd {a m e x low high : ℕ} (hm : 0 < m)
    (hlo : low ≤ x) (hhi : x ≤ high) (div : m ∣ a*x+e) :
    hasMultiple (a.gcd m) m (a.gcdA m) e low high = true := by
  obtain ⟨y,hy⟩ := div
  let g := a.gcd m
  let u := a.gcdA m
  let v := a.gcdB m
  have GB : (g:ℤ) = a*u + m*v := Nat.gcd_eq_gcd_ab a m
  have G0 : (0:ℤ) ≤ g := by positivity
  have M0 : (0:ℤ) < m := by exact_mod_cast hm
  have XY : (a:ℤ)*x+e = m*y := by exact_mod_cast hy
  let z := (y:ℤ)*u + v*x
  have mult : (g:ℤ)*x + e*u = z*m := by
    calc
      (g:ℤ)*x + e*u = ((a:ℤ)*x+e)*u + (m:ℤ)*v*x := by rw [GB]; ring
      _ = z*m := by rw [XY]; dsimp [z]; ring
  have lo := mul_le_mul_of_nonneg_left (show (low:ℤ) ≤ x by exact_mod_cast hlo) G0
  have hi := mul_le_mul_of_nonneg_left (show (x:ℤ) ≤ high by exact_mod_cast hhi) G0
  apply decide_eq_true
  exact lt_of_lt_of_le ((Int.ediv_lt_iff_lt_mul M0).mpr (show (g:ℤ)*low+e*u-1 < z*m by omega))
    ((Int.le_ediv_iff_mul_le M0).mpr (show z*m ≤ (g:ℤ)*high+e*u by omega))

lemma excessHasMultiple {k u : ℕ}
    {e low high M : ℕ} (hM : 0 < M) (hd : M ∣ sigma 1 (k*u))
    (eq : 2*k*u+e = sigma 1 (k*u)) (lo : low ≤ u) (hi : u ≤ high) :
    hasMultiple ((2*k).gcd M) M ((2*k).gcdA M) e low high = true := by
  exact hasMultiple_of_dvd hM lo hi (eq ▸ hd)

end OMA.WeirdThirteen

/- Combine admissible residue windows with checked low subset sums. -/
open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

def windowCoverOK (k M L bits lo hi : ℕ) : Bool :=
  let g := (2*k).gcd M
  let v := (2*k).gcdA M
  (List.range L).all fun e =>
    decide (e=0) || bits.testBit e || decide (¬g∣e) || !(hasMultiple g M v e lo hi)

lemma windowCoverOK_sound {k u M L bits lo hi : ℕ} (hk : 0<k) (hu : 0<u)
    (positive : 0<M) (hM : M ∣ sigma 1 (k*u)) (hl : lo ≤ u) (hh : u ≤ hi)
    (hL : L ≤ k*u) (ab : 2*(k*u) < sigma 1 (k*u))
    (low : ∀ e < L, bits.testBit e = true → ∃ T ⊆ (k*u).properDivisors, T.sum id = e)
    (mid : Cover (k*u).properDivisors L ((k*u).properDivisors.sum id-L))
    (check : windowCoverOK k M L bits lo hi = true) : (k*u).Pseudoperfect := by
  let n := k*u
  let E := sigma 1 n - 2*n
  have hn : 0<n := Nat.mul_pos hk hu
  have pos : 0<E := Nat.sub_pos_of_lt ab
  have eq : 2*n+E=sigma 1 n := by dsimp [E,n]; omega
  by_cases he : E<L
  · have test := List.all_eq_true.mp check E (List.mem_range.mpr he)
    have dvd1 : (2*k).gcd M ∣ sigma 1 n := (Nat.gcd_dvd_right ..).trans hM
    have dvd2 : (2*k).gcd M ∣ 2*n := by
      dsimp [n]
      rw [←Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    have hd : (2*k).gcd M ∣ E := Nat.dvd_sub dvd1 dvd2
    have e2 : 2*k*u+E=sigma 1 (k*u) := by simpa only [n,Nat.mul_assoc] using eq
    have test' := excessHasMultiple positive hM e2 hl hh
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at test
    have bit : bits.testBit E = true := by
      rcases test with ((z | t) | d) | w
      · omega
      · exact t
      · exact (d hd).elim
      · simp [test'] at w
    obtain ⟨T,hT,hE⟩ := low E he bit
    apply pseudoOfExcessCover (D:=n.properDivisors) (L:=E) (H:=E) hn (by rfl) _ eq.symm le_rfl le_rfl
    intro z hz hz'
    exact ⟨T,hT,by omega⟩
  · rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
    change 2*n+E=n.properDivisors.sum id+n at eq
    obtain ⟨T,hT,hv⟩ := mid n hL (show n ≤ n.properDivisors.sum id-L by omega)
    exact ⟨hn,T,hT,hv⟩

end OMA.WeirdThirteen

/- A finite collection of possible low excesses handles a whole subtree. -/
open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

def lowWindows (k s L bits lo hi : ℕ) : Bool :=
  let g := (2*k).gcd s
  let v := (2*k).gcdA s
  decide (L ≤ g) || (List.range ((L-1)/g)).all fun i =>
    let e := g*(i+1)
    bits.testBit e || !(hasMultiple g s v e lo hi)

private lemma lowWindows_sound {k s L bits lo hi : ℕ} (hk : 0<k)
    (ok : lowWindows k s L bits lo hi = true) :
    windowCoverOK k s L bits lo hi = true := by
  let g := (2*k).gcd s
  have gpos : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by decide) hk)
  unfold windowCoverOK
  apply List.all_eq_true.mpr
  intro e he
  have elt := List.mem_range.mp he
  by_cases ez : e=0
  · simp [ez]
  by_cases div : g ∣ e
  · have le := Nat.le_of_dvd (show 0<e by omega) div
    simp only [lowWindows,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with large | yes
    · change L≤g at large
      omega
    · obtain ⟨j,rfl⟩ := div
      have jp : 0<j := by by_contra! hj; simp [show j=0 by omega] at ez
      have jle : j ≤ (L-1)/g := (Nat.le_div_iff_mul_le gpos).mpr (by simpa only [Nat.mul_comm j g] using (show g*j ≤ L-1 by omega))
      have t := List.all_eq_true.mp yes (j-1) (List.mem_range.mpr (show j-1 < (L-1)/g by omega))
      rw [show j-1+1=j by omega,Bool.or_eq_true] at t
      change (decide (g*j=0) || bits.testBit (g*j) || decide (¬g ∣ g*j) || !hasMultiple g s ((2*k).gcdA s) (g*j) lo hi)=true
      rcases t with bit | empty
      · change bits.testBit (g*j) = true at bit
        rw [bit]
        simp
      · change (!hasMultiple g s ((2*k).gcdA s) (g*j) lo hi)=true at empty
        rw [Bool.or_eq_true]
        exact Or.inr empty
  · change (decide (e=0) || bits.testBit e || decide (¬g∣e) || !hasMultiple g s ((2*k).gcdA s) e lo hi)=true
    simp [div]

def stopOK (bits : ℕ → ℕ → ℕ) (k s L b remaining lo : ℕ) : Bool :=
  let S := s-k
  let Q := (S+1-2*L)/L
  let M := min Q (b*b)
  decide (0<L ∧ 2*L≤S ∧ k+2*L≤b*S+1 ∧ 10^21≤k*Q*M^(remaining-1)) &&
    lowWindows k s L (bits k L) lo ((10^21-1)/k)

lemma stopOK_sound {bits : ℕ → ℕ → ℕ} {k s L b lo : ℕ} {fs : List (ℕ×ℕ)}
    (hk : 0<k) (hs : sigma 1 k = s) (hv : factValid fs = true) (cp : k.Coprime (factValue fs))
    (pos : ∀ a ∈ fs, b ≤ a.1 ∧ 1 ≤ a.2) (ordered : fs.Pairwise (fun p q => p.1 ≤ q.1))
    (size : k*factValue fs < 10^21) (lowBound : lo ≤ factValue fs)
    (ab : 2*(k*factValue fs) < sigma 1 (k*factValue fs))
    (hL : L ≤ k*factValue fs)
    (middle : Cover k.properDivisors L (k.properDivisors.sum id-L))
    (low : ∀ e < L, (bits k L).testBit e = true →
      ∃ T ⊆ (k*factValue fs).properDivisors, T.sum id=e)
    (ok : stopOK bits k s L b fs.length lo = true) : (k*factValue fs).Pseudoperfect := by
  simp only [stopOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lpos,sLo,kLo,capLo⟩,win⟩ := ok
  have sig : k.properDivisors.sum id = s-k := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have qLo := Nat.div_mul_le_self (s-k+1-2*L) L
  have hsum : (s-k+1-2*L)/L*L+2*L ≤ k.properDivisors.sum id+1 := by omega
  have Qcover := tailCoverUniform hk lpos (min_le_left _ _) (min_le_right _ _)
    hv cp pos ordered size capLo (sig ▸ sLo) hsum (sig ▸ kLo) middle
  have hpos : 0<factValue fs := by
    by_contra! bad
    have hz : factValue fs=0 := by omega
    simp [hz] at ab
  have spos : 0<s := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have dvd : s ∣ sigma 1 (k*factValue fs) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cp,hs]
    exact dvd_mul_right _ _
  have hhi : factValue fs ≤ (10^21-1)/k :=
    (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
  exact windowCoverOK_sound hk hpos spos dvd lowBound hhi hL ab low Qcover (lowWindows_sound hk win)

end OMA.WeirdThirteen

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

def BitWitnesses (A : Finset ℕ) (L bits : ℕ) : Prop :=
  ∀ z < L, bits.testBit z = true → ∃ T ⊆ A, T.sum id = z

def addLowBits (L bits : ℕ) : List ℕ → ℕ
  | [] => bits
  | d :: ds =>
    let b := addLowBits L bits ds
    (b ||| (b <<< d)) % (2^L)

lemma addLowBits_sound {A : Finset ℕ} {L bits : ℕ} {ds : List ℕ}
    (hold : BitWitnesses A L bits) (hnd : ds.Nodup)
    (hfresh : ∀ d ∈ ds, d ∉ A) :
    BitWitnesses (A ∪ ds.toFinset) L (addLowBits L bits ds) := by
  induction ds with
  | nil => simpa [addLowBits] using hold
  | cons d ds ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    have prev := ih htail (fun x hx => hfresh x (by simp [hx]))
    intro z hz hbit
    simp only [addLowBits,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hbit
    have sub : A ∪ ds.toFinset ⊆ A ∪ (d::ds).toFinset :=
      Finset.union_subset_union_right (by simp)
    rcases hbit.2 with h | ⟨hle,h⟩
    · obtain ⟨T,hT,hsum⟩ := prev z hz h
      exact ⟨T,hT.trans sub,hsum⟩
    · obtain ⟨T,hT,hsum⟩ := prev (z-d) (by omega) h
      have hnot' : d ∉ T := fun hx => by
        rcases Finset.mem_union.mp (hT hx) with ha | hb
        · exact hfresh d (by simp) ha
        · exact hnot (List.mem_toFinset.mp hb)
      refine ⟨insert d T,Finset.insert_subset (by simp) (hT.trans sub),?_⟩
      rw [Finset.sum_insert hnot',id_eq,hsum]
      omega

/-- Low subset sums of the actual divisors of a numerical prefix. -/
def prefixBits (k L : ℕ) : ℕ :=
  addLowBits L 1 ((List.range L).filter fun d => d != 0 && k%d == 0)

lemma prefixBits_witnesses {k L : ℕ} (hk : 0<k) :
    BitWitnesses k.divisors L (prefixBits k L) := by
  let ds := (List.range L).filter fun d => d != 0 && k%d == 0
  have h0 : BitWitnesses ∅ L 1 := by
    intro z _ hz
    obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅,by simp,by simp⟩
  have h := addLowBits_sound (ds:=ds) h0 (List.nodup_range.filter _) (by simp)
  intro z hz hb
  obtain ⟨T,hT,hz'⟩ := h z hz hb
  refine ⟨T,hT.trans ?_,hz'⟩
  simp only [Finset.empty_union]
  intro x hx
  obtain ⟨_,hdiv⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true,beq_iff_eq] at hdiv
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdiv.2,hk.ne'⟩

lemma bitWitnesses_promote {k n L bits : ℕ} (hk : k ∣ n) (hl : L ≤ n)
    (w : BitWitnesses k.divisors L bits) :
    ∀ z < L, bits.testBit z = true → ∃ T ⊆ n.properDivisors, T.sum id = z := by
  intro z hz h
  obtain ⟨T,hT,hsum⟩ := w z hz h
  refine ⟨T,?_,hsum⟩
  intro d hd
  have hm : d ≤ T.sum id := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hd
  rw [hsum] at hm
  exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hT hd)).1.trans hk,
    hm.trans_lt (hz.trans_le hl)⟩

lemma prefixBits_sound {k u L : ℕ} (hk : 0<k) (hL : L ≤ k*u) :
    ∀ z < L, (prefixBits k L).testBit z = true →
      ∃ T ⊆ (k*u).properDivisors, T.sum id = z :=
  bitWitnesses_promote (dvd_mul_right k u) hL (prefixBits_witnesses hk)

end OMA.WeirdThirteen

/- Apply the uniform-interval cutoff to an actual prime-power factorization. -/
open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

lemma stopActual {n L lo b : ℕ} {pre tail : List (ℕ×ℕ)} (a : Actual n (pre++tail))
    (hs : n<10^21) (ht : tail ≠ []) (bh : ∀ x ∈ tail, b ≤ x.1) (hlo : lo ≤ factValue tail)
    (cov : 0<L → GrowCover (factValue pre) L)
    (ok : stopOK prefixBits (factValue pre) (factSigma pre) L b tail.length lo = true) : n.Pseudoperfect := by
  obtain ⟨vp,vt,cp⟩ := factValid_append_split a.valid
  have hk := factValue_pos_of_valid vp
  have htpos := factValue_pos_of_valid vt
  have sg := sigmaFact pre vp
  have val := a.value
  rw [factValue_append_factors] at val
  have pp : ∀ x ∈ tail, b ≤ x.1 ∧ 1 ≤ x.2 :=
    fun x hx => ⟨bh x hx,(a.factors x (List.mem_append_right pre hx)).2.2⟩
  have st := (List.pairwise_append.mp a.sorted).2.1
  have ord := st.imp (fun h => Nat.le_of_lt h)
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have j := a.abundant
    unfold Nat.Abundant at j
    omega
  have input := ok
  simp only [stopOK,Bool.and_eq_true,decide_eq_true_eq] at input
  have lp := input.1.1
  have sLo := input.1.2.1
  have defic := a.deficientPrefix ht
  have lower : L ≤ factValue pre := by omega
  have lower' := lower.trans (Nat.le_mul_of_pos_right _ htpos)
  rw [← val] at hs ab ⊢
  exact stopOK_sound hk sg vt cp pp ord hs hlo ab lower' (cov lp)
    (prefixBits_sound hk lower') ok

end OMA.WeirdThirteen

namespace OMA.WeirdThirteen
open OMA.WeirdSeven OMA.WeirdSeven.H3

def StopSound13 (stop : StopTest13) : Prop :=
  ∀ {n L u b} {pre tail : List (ℕ × ℕ)}, Actual n (pre++tail) → n<10^21 → tail≠[] →
    (∀ x∈tail, b ≤ x.1) → u ≤ factValue tail → (0<L → GrowCover (factValue pre) L) →
    stop (factValue pre) (factSigma pre) L b tail.length u = true → n.Pseudoperfect

lemma guardActual {stop : StopTest13} (good : StopSound13 stop) {n L lo v : ℕ}
    {ps : List ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (cap : n<10^21) (nt : tail ≠ []) (A : Atlas lo v ps) (lp : 2≤lo)
    (floors : ∀ a∈tail, lo≤a.1) (cov : 0<L → GrowCover (factValue pre) L)
    (ok : guarded13 stop v tail.length (factValue pre) (factSigma pre) L ps = true) :
    n.Pseudoperfect := by
  rcases guarded13_cases ok with bad | bad | ⟨_,st⟩
  · exact (Nat.not_le_of_lt (f.deficientPrefix nt) bad).elim
  · rw [f.cut13_false cap A lp floors] at bad
    contradiction
  · exact good f cap nt (fun a h => A.head_le (f.factors a (List.mem_append_right _ h)).1 (floors a h))
      (f.minRest_le A lp floors) cov st

def StepSound13 (seed repair : SeedLookup) : Prop :=
  ∀ {pre : List (ℕ×ℕ)} {p e L},
    factValid (pre++[(p,e)]) = true → (∀ a∈pre++[(p,e)], 0<a.2) →
    (0<L → GrowCover (factValue pre) L) →
    let W := coverStep seed repair pre (factValue pre) (factSigma pre) L p e
    0<W → GrowCover (factValue (pre++[(p,e)])) W

lemma dfsActual {stop : StopTest13} {seed repair : SeedLookup}
    (good : StopSound13 stop) (step : StepSound13 seed repair) {n v : ℕ} (cap : n<10^21)
    (r : ℕ) {pre tail : List (ℕ × ℕ)} {lo L : ℕ} {ps : List ℕ}
    (len : tail.length = r) (f : Actual n (pre++tail)) (A : Atlas lo v ps) (lp : 2≤lo)
    (floors : ∀ a∈tail, lo≤a.1) (cov : 0<L → GrowCover (factValue pre) L)
    (ok : dfs13 stop seed repair v r pre (factValue pre) (factSigma pre) L ps = true) :
    n.Pseudoperfect := by
  induction r using Nat.strong_induction_on generalizing pre tail lo L ps with
  | h r ih =>
    cases r with
    | zero => simp [dfs13] at ok
    | succ r =>
      have nt : tail ≠ [] := by intro h; simp [h] at len
      cases r with
      | zero => exact guardActual good f cap nt A lp floors cov (by simpa [len,dfs13] using ok)
      | succ j =>
        rcases dfs13_cases ok with guard | check
        · exact guardActual good f cap nt A lp floors cov (by simpa [len] using guard)
        · cases tail with
          | nil => contradiction
          | cons a t =>
            obtain ⟨p,e⟩ := a
            have len' : t.length = j+1 := by simpa using len
            have nt' : t ≠ [] := by intro z; simp [z] at len'
            rw [←len'] at check
            obtain ⟨post,at',ok'⟩ := f.primes13_extract cap nt' A lp (floors (p,e) (.head _)) check
            let pre' := pre ++ [(p,e)]
            have f' : Actual n (pre'++t) := by simpa [pre'] using f
            have vp := (factValid_append_split f'.valid).1
            have exps : ∀ a∈pre', 0<a.2 := fun a ha => (f'.factors a (List.mem_append_left t ha)).2.2
            have cov' := step vp exps cov
            have lt' := (List.pairwise_cons.mp (List.pairwise_append.mp f.sorted).2.1).1
            have fp := (f.factors (p,e) (List.mem_append_right pre (.head _))).1
            apply ih (j+1) (by omega) len' f' at' (by have := fp.two_le; omega)
              (fun a ha => lt' a ha) cov'
            simpa [pre',factValue_append_factors,factSigma_append,factValue,factSigma,len'] using ok'

end OMA.WeirdThirteen

/- Apply the eleven initial-exponent certificates to a thirteen-prime primitive abundant integer. -/

namespace OMA.WeirdThirteen
open OMA.WeirdSeven OMA.WeirdSeven.H3

private lemma rootGeom (q e : ℕ) : geomExec q e = geom q e := by
  induction e with
  | zero => simp [geomExec,geom]
  | succ e ih =>
    rw [geomExec,ih]
    unfold geom
    rw [geom_sum_succ (n := e+1),Nat.mul_comm q]

def rootRow13 (stop : StopTest13) (seed repair : SeedLookup) (e : ℕ) : Bool :=
  dfs13 stop seed repair 1300 12 [(3,e)] (3^e) (geomExec 3 e) 0 primeAtlas

def RootTable13 (stop : StopTest13) (seed repair : SeedLookup) : Prop :=
  ∀ e, 1 ≤ e → e ≤ 11 → rootRow13 stop seed repair e = true

lemma stepSoundOfLookups {seed repair : SeedLookup}
    (hs : SeedLookupSound seed) (hr : SeedLookupSound repair) : StepSound13 seed repair := by
  intro pre p e L hv he cov
  apply coverStep_sound hs hr hv (he (p,e) (by simp))
  by_cases h : L = 0
  · exact Or.inl h
  · exact Or.inr (cov (by omega))

lemma rootActual13 {stop : StopTest13} {seed repair : SeedLookup}
    (good : StopSound13 stop) (step : StepSound13 seed repair)
    (table : RootTable13 stop seed repair) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H4 := by
  intro n cap odd ab prim h3 card
  obtain ⟨e,tail,_,ht,f⟩ := thirteenFactorization odd ab prim h3 card
  obtain ⟨he,he'⟩ := f.initialExponent cap ht
  have low (a) (ha : a ∈ tail) : 4 ≤ a.1 := (List.pairwise_cons.mp f.sorted).1 a ha
  have row := table e he he'
  apply dfsActual (pre := [(3,e)]) (L := 0) good step cap 12 ht f primeAtlasFull (by decide) low (by omega)
  simpa only [rootRow13,rootGeom,factValue,factSigma,mul_one] using row

end OMA.WeirdThirteen

namespace OMA.WeirdThirteen

/-- The first Bézout coefficient, using a structural recursion counter. -/
def coefficient13 : ℕ → ℕ → ℕ → ℤ → ℤ → Option ℤ
  | 0, _, _, _, _ => none
  | _+1, 0, _, _, a' => some a'
  | fuel+1, r+1, r', a, a' =>
    coefficient13 fuel (r'%(r+1)) (r+1) (a' - (r'/(r+1):ℕ)*a) a

lemma coefficient13_spec {fuel r r' : ℕ} {a a' c : ℤ}
    (h : coefficient13 fuel r r' a a' = some c) (b b' : ℤ) :
    c = (Nat.xgcdAux r a b r' a' b').2.1 := by
  induction fuel generalizing r r' a a' b b' with
  | zero => simp [coefficient13] at h
  | succ fuel ih =>
    cases r with
    | zero => simpa [coefficient13, Nat.xgcd_zero_left, eq_comm] using h
    | succ r =>
      rw [Nat.xgcdAux_rec (Nat.succ_pos r)]
      exact ih h _ _

def fastGcdA13 (x y : ℕ) : ℤ :=
  (coefficient13 128 x y 1 0).getD (x.gcdA y)

lemma fastGcdA13_eq (x y : ℕ) : fastGcdA13 x y = x.gcdA y := by
  unfold fastGcdA13
  cases h : coefficient13 128 x y 1 0 with
  | none => rfl
  | some c => exact coefficient13_spec h 0 1

def lowFast13 (k s L bits lo hi : ℕ) : Bool :=
  let g := (2*k).gcd s
  let v := fastGcdA13 (2*k) s
  decide (L ≤ g) || (List.range ((L-1)/g)).all fun i =>
    let e := g*(i+1)
    bits.testBit e || !(hasMultiple g s v e lo hi)

lemma lowFast13_eq (k s L bits lo hi : ℕ) :
    lowFast13 k s L bits lo hi = lowWindows k s L bits lo hi := by
  simp only [lowFast13, lowWindows, fastGcdA13_eq]

def fastStop13 (bits : ℕ → ℕ → ℕ) (k s L b remaining lo : ℕ) : Bool :=
  let S := s-k
  let Q := (S+1-2*L)/L
  let M := min Q (b*b)
  decide (0<L ∧ 2*L≤S ∧ k+2*L≤b*S+1 ∧ 10^21≤k*Q*M^(remaining-1)) &&
    lowFast13 k s L (bits k L) lo ((10^21-1)/k)

lemma fastStop13_eq (bits : ℕ → ℕ → ℕ) (k s L b remaining lo : ℕ) :
    fastStop13 bits k s L b remaining lo = stopOK bits k s L b remaining lo := by
  simp only [fastStop13, stopOK, lowFast13_eq]

end OMA.WeirdThirteen

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

/-- Test the arithmetic progression of possible tail products for a fixed excess.
A window containing more than sixteen candidates stays open. -/
def probeWindow13 (accept : ℕ → Bool) (g m : ℕ) (v : ℤ) (e lo hi : ℕ) : Bool :=
  let t := (e : ℤ)*v
  let first := ((g:ℤ)*lo+t-1)/(m:ℤ)+1
  let last := ((g:ℤ)*hi+t)/(m:ℤ)
  if last < first then false else
    decide (15 < last-first) || (List.range ((last-first).toNat+1)).any fun i =>
      accept ((((first+(i:ℤ))*m-t)/(g:ℤ)).toNat)

lemma probeWindow13_actual {accept : ℕ → Bool} {a m e x lo hi : ℕ}
    (ha : 0<a) (hm : 0 < m) (hlo : lo≤x) (hhi : x≤hi) (hd : m ∣ a*x+e)
    (yes : accept x = true) :
    probeWindow13 accept (a.gcd m) m (fastGcdA13 a m) e lo hi = true := by
  rw [fastGcdA13_eq]
  obtain ⟨y,hy⟩ := hd
  let g := a.gcd m
  let u := a.gcdA m
  let v := a.gcdB m
  let z := (y:ℤ)*u + v*x
  let t := (e:ℤ)*u
  let first := ((g:ℤ)*lo+t-1)/(m:ℤ)+1
  let last := ((g:ℤ)*hi+t)/(m:ℤ)
  have gb : (g:ℤ) = a*u + m*v := Nat.gcd_eq_gcd_ab a m
  have gp : (0:ℤ) < g := by exact_mod_cast Nat.gcd_pos_of_pos_left m ha
  have mp : (0:ℤ) < m := by exact_mod_cast hm
  have xy : (a:ℤ)*x+e = m*y := by exact_mod_cast hy
  have mult : (g:ℤ)*x+t=z*m := by
    calc
      (g:ℤ)*x+t = ((a:ℤ)*x+e)*u+m*v*x := by dsimp [t]; rw [gb]; ring
      _ = z*m := by rw [xy]; dsimp [z]; ring
  have h1 := mul_le_mul_of_nonneg_left (show (lo:ℤ)≤x by exact_mod_cast hlo) gp.le
  have h2 := mul_le_mul_of_nonneg_left (show (x:ℤ)≤hi by exact_mod_cast hhi) gp.le
  have below : first ≤ z := by
    have h := (Int.ediv_lt_iff_lt_mul mp).mpr (show (g:ℤ)*lo+t-1<z*m by omega)
    dsimp [first]; omega
  have above : z ≤ last := (Int.le_ediv_iff_mul_le mp).mpr (by omega)
  change (if last < first then false else
    decide (15 < last-first) || (List.range ((last-first).toNat+1)).any fun i =>
      accept ((((first+(i:ℤ))*m-t)/(g:ℤ)).toNat)) = true
  rw [if_neg (by omega : ¬last < first), Bool.or_eq_true]
  apply Or.inr
  apply List.any_eq_true.mpr
  refine ⟨(z-first).toNat, List.mem_range.mpr (by omega), ?_⟩
  have idz : first+((z-first).toNat:ℤ)=z := by omega
  rw [idz, show z*(m:ℤ)-t=(g:ℤ)*x by omega, Int.mul_ediv_cancel_left _ gp.ne']
  simpa using yes

/-- Modular window bounds suffice on the low, unrepresented multiples of the gcd. -/
def probeLow13 (accept : ℕ → Bool) (k m L bits lo hi : ℕ) : Bool :=
  let g := (2*k).gcd m
  let v := fastGcdA13 (2*k) m
  decide (L ≤ g) || (List.range ((L-1)/g)).all fun i =>
    let e := g*(i+1)
    bits.testBit e || !(probeWindow13 accept g m v e lo hi)

lemma probeLow13_bit {accept : ℕ → Bool} {k m L bits lo hi x e : ℕ}
    (hk : 0<k) (hm : 0 < m) (hlo : lo≤x) (hhi : x≤hi) (he : 0<e) (hL : e<L)
    (hd : m ∣ (2*k)*x+e) (yes : accept x = true)
    (ok : probeLow13 accept k m L bits lo hi = true) : bits.testBit e = true := by
  let g := (2*k).gcd m
  have apos : 0<2*k := Nat.mul_pos (by decide) hk
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ apos
  have dv1 : g ∣ (2*k)*x+e := (Nat.gcd_dvd_right ..).trans hd
  have dv2 : g ∣ (2*k)*x := dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) x
  have gd : g ∣ e := (Nat.dvd_add_right dv2).mp dv1
  have rel := Nat.le_of_dvd he gd
  simp only [probeLow13, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with large | entries
  · change L≤g at large
    omega
  obtain ⟨j,hj⟩ := gd
  have jpos : 0<j := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hj; omega
  have jle : j ≤ (L-1)/g := (Nat.le_div_iff_mul_le gp).mpr (by simpa [Nat.mul_comm j g] using (show g*j≤L-1 by omega))
  have use := List.all_eq_true.mp entries (j-1) (List.mem_range.mpr (show j-1<(L-1)/g by omega))
  change (bits.testBit (g*(j-1+1)) || !probeWindow13 accept g m (fastGcdA13 (2*k) m)
    (g*(j-1+1)) lo hi)=true at use
  rw [show j-1+1=j by omega, ←hj, probeWindow13_actual apos hm hlo hhi hd yes] at use
  simpa using use

/-- The modular divisor and the admissible product interval may be sharpened
independently of the lower prime bound used by the cover theorem. -/
def probeStop13 (accept : ℕ → Bool) (bits k s L b remaining lo hi m : ℕ) : Bool :=
  let S := s-k
  let Q := (S+1-2*L)/L
  let M := min Q (b*b)
  decide (0<L ∧ 2*L≤S ∧ k+2*L≤b*S+1 ∧ 10^21≤k*Q*M^(remaining-1)) &&
    probeLow13 accept k m L bits lo hi

lemma probeStop13_sound {accept : ℕ → Bool} {bits k s L b lo hi m : ℕ}
    {fs : List (ℕ×ℕ)} (hk : 0<k) (hs : sigma 1 k=s) (hv : factValid fs=true)
    (cp : k.Coprime (factValue fs)) (pos : ∀ a ∈ fs, b ≤ a.1 ∧ 1 ≤ a.2)
    (ordered : fs.Pairwise (fun p q => p.1 ≤ q.1))
    (size : k*factValue fs < 10^21)
    (hlow : sigma 1 (k*factValue fs) < 2*(k*factValue fs)+L → lo ≤ factValue fs)
    (hhigh : factValue fs ≤ hi)
    (mpos : 0 < m) (md : m ∣ sigma 1 (k*factValue fs)) (yes : accept (factValue fs)=true)
    (ab : 2*(k*factValue fs) < sigma 1 (k*factValue fs)) (hL : L ≤ k*factValue fs)
    (middle : Cover k.properDivisors L (k.properDivisors.sum id-L))
    (low : ∀ e < L, bits.testBit e = true →
      ∃ T ⊆ (k*factValue fs).properDivisors, T.sum id=e)
    (ok : probeStop13 accept bits k s L b fs.length lo hi m = true) :
    (k*factValue fs).Pseudoperfect := by
  simp only [probeStop13,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lpos,sLo,kLo,capLo⟩,win⟩ := ok
  have sig : k.properDivisors.sum id=s-k := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]; simp
  have qLo := Nat.div_mul_le_self (s-k+1-2*L) L
  have hsum : (s-k+1-2*L)/L*L+2*L ≤ k.properDivisors.sum id+1 := by omega
  have Qcover := tailCoverUniform hk lpos (min_le_left _ _) (min_le_right _ _)
    hv cp pos ordered size capLo (sig ▸ sLo) hsum (sig ▸ kLo) middle
  let n := k*factValue fs
  let E := sigma 1 n-2*n
  have hn : 0<n := Nat.mul_pos hk (factValue_pos_of_valid hv)
  have epos : 0<E := Nat.sub_pos_of_lt ab
  have eq : 2*n+E = sigma 1 n := by dsimp [n,E]; omega
  by_cases he : E<L
  · have div : m ∣ 2*k*factValue fs+E := by rwa [Nat.mul_assoc,eq]
    have close : sigma 1 n < 2*n+L := by omega
    have bit := probeLow13_bit hk mpos (hlow close) hhigh epos he div yes win
    obtain ⟨T,hT,hE⟩ := low E he bit
    apply pseudoOfExcessCover (D:=n.properDivisors) (L:=E) (H:=E) hn (by rfl) _ eq.symm le_rfl le_rfl
    intro z hz hz'
    exact ⟨T,hT,by omega⟩
  · rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
    change 2*n+E=n.properDivisors.sum id+n at eq
    obtain ⟨T,hT,ht⟩ := Qcover n hL (show n ≤ n.properDivisors.sum id-L by omega)
    exact ⟨hn,T,hT,ht⟩

end OMA.WeirdThirteen

open OMA.WeirdSeven

namespace OMA.WeirdThirteen

/-- Exclude a prefix using the primitive-abundance bound before modular arithmetic. -/
def stopAM13 (test : StopTest13) (k s L b remaining lo : ℕ) : Bool :=
  decide (1 < remaining ∧ 10^21*(2*k-s)^remaining ≤ k*(s*(remaining-1))^remaining)
    || test k s L b remaining lo

lemma stopAM13_actual {n b L lo : ℕ} {pre tail : List (ℕ×ℕ)}
    {test : StopTest13} (f : Actual n (pre++tail)) (size : n < 10^21)
    (ok : stopAM13 test (factValue pre) (factSigma pre) L b tail.length lo = true) :
    test (factValue pre) (factSigma pre) L b tail.length lo = true := by
  simp only [stopAM13, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨range,cut⟩ | checked
  · have h := f.prefixAM range
    exact False.elim ((not_le_of_gt h) ((Nat.mul_le_mul_right _ size.le).trans cut))
  · exact checked

end OMA.WeirdThirteen

open Finset ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

/-- The divisor sum contains u and all the distinct divisors u/p. -/
private lemma recipSigma (u : ℕ) (hp : 0<u) :
    (u:ℝ)*(1+∑ p ∈ u.primeFactors, (p:ℝ)⁻¹) ≤ sigma 1 u := by
  let f (p : ℕ) := u/p
  have eqn p (h : p ∈ u.primeFactors) : f p*p=u :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors h)
  have inj : Set.InjOn f (u.primeFactors : Set ℕ) := by
    intro p hp' q hq he
    have eq := eqn q hq
    rw [←he] at eq
    have ppos : 0<f p := by
      apply Nat.div_pos (Nat.le_of_dvd hp (Nat.dvd_of_mem_primeFactors hp')) (Nat.prime_of_mem_primeFactors hp').pos
    exact Nat.eq_of_mul_eq_mul_left ppos ((eqn p hp').trans eq.symm)
  have sub : u.primeFactors.image f ⊆ u.properDivisors := by
    intro x hx
    obtain ⟨p,hm,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_properDivisors.mpr ⟨⟨p,(eqn p hm).symm⟩, Nat.div_lt_self hp (Nat.prime_of_mem_primeFactors hm).one_lt⟩
  have nn := Finset.sum_le_sum_of_subset_of_nonneg (f:=id) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image (fun _ ha _ hb eq => inj ha hb eq)] at nn
  have nh : u+∑ p ∈ u.primeFactors, u/p ≤ sigma 1 u := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ p ∈ u.primeFactors,u/p ≤ u.properDivisors.sum id at nn
    simp only [id_eq] at nn
    omega
  have rr := (Nat.cast_le (α:=ℝ)).mpr nh
  push_cast at rr
  rw [mul_add, mul_one, Finset.mul_sum]
  refine (le_of_eq (congrArg ((u:ℝ)+·) (Finset.sum_congr rfl ?_))).trans rr
  intro p hp'
  rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp') (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp').ne_zero)]
  rfl

def closeFloor13 (k s L r lo : ℕ) : ℕ :=
  max lo ((s*r*lo / ((2*k-s)*lo+L))^r)

lemma closeFloor13_le {k s L u lo : ℕ} (hu : 0<u) (hs : 0<s) (hlo : lo≤u)
    (hd : s ≤ 2*k) (hnear : s*sigma 1 u < 2*k*u+L) :
    closeFloor13 k s L u.primeFactors.card lo ≤ u := by
  unfold closeFloor13
  apply max_le hlo
  let q := s*u.primeFactors.card*lo / ((2*k-s)*lo+L)
  change q^u.primeFactors.card ≤ u
  by_cases hr : u.primeFactors.card=0
  · simpa [hr] using (show 1≤u by omega)
  by_cases hq : q=0
  · simp [hq,zero_pow hr]
  by_cases hl : lo=0
  · simp [q,hl] at hq
  have ur : (0:ℝ)<u := by exact_mod_cast hu
  have sr : (0:ℝ)<s := by exact_mod_cast hs
  have lr : (0:ℝ)<lo := by exact_mod_cast Nat.pos_of_ne_zero hl
  have qr : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq
  let S := ∑ p ∈ u.primeFactors, (p:ℝ)⁻¹
  have sm := recipSigma u hu
  change (u:ℝ)*(1+S) ≤ _ at sm
  have near := (Nat.cast_lt (α:=ℝ)).mpr hnear
  push_cast at near
  let delta := (2*k-s : ℕ)
  have delt : (delta:ℝ)=2*(k:ℝ)-(s:ℝ) := by simp [delta,Nat.cast_sub hd]
  have cut : (s:ℝ)*u*S < (delta:ℝ)*u + L := by
    have h := (mul_le_mul_of_nonneg_left sm sr.le).trans_lt near
    rw [delt]
    linarith only [h]
  have window : ((s:ℝ)*lo)*S < delta*lo + (L:ℝ) := by
    apply lt_of_mul_lt_mul_right (a:= (u:ℝ))
    have le : (lo:ℝ)*L ≤ (u:ℝ)*L := by gcongr
    nlinarith only [mul_lt_mul_of_pos_left cut lr,le]
    exact ur.le
  have floor_nat : q*(delta*lo+L) ≤ s*u.primeFactors.card*lo := Nat.div_mul_le_self _ _
  have floor := (Nat.cast_le (α:=ℝ)).mpr floor_nat
  push_cast at floor
  have hsum : (q:ℝ)*S < u.primeFactors.card := by
    apply lt_of_mul_lt_mul_right (a:= (s:ℝ)*lo)
    nlinarith only [(mul_lt_mul_of_pos_left window qr).trans_le floor]
    exact (mul_pos sr lr).le
  have logarithm := Finset.sum_le_sum (s:=u.primeFactors) (fun p hp =>
    Real.log_le_sub_one_of_pos (show 0 < (q:ℝ)/p from div_pos qr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)))
  rw [Finset.sum_sub_distrib] at logarithm
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,←Finset.mul_sum] at logarithm
  have hp' : 0 < ∏ p ∈ u.primeFactors,(p:ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  have lneg : Real.log (∏ p ∈ u.primeFactors,(q:ℝ)/p) < 0 := by
    rw [Real.log_prod (fun p hp => (div_pos qr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)).ne')]
    simpa only [div_eq_mul_inv] using (lt_of_le_of_lt logarithm (sub_neg.mpr hsum))
  have hpLt : (∏ p ∈ u.primeFactors,(q:ℝ)/p)<1 := by
    by_contra! HH
    exact lneg.not_ge (Real.log_nonneg HH)
  rw [Finset.prod_div_distrib,Finset.prod_const,div_lt_iff₀ hp',one_mul] at hpLt
  have tail : q^u.primeFactors.card ≤ ∏ p ∈ u.primeFactors,p := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    simpa only [Nat.cast_pow,Nat.cast_prod] using hpLt.le
  exact tail.trans (Nat.le_of_dvd hu u.prod_primeFactors_dvd)

end OMA.WeirdThirteen

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

def nearStop13 (stop : StopTest13) (k s L b r lo : ℕ) : Bool :=
  stop k s L b r (closeFloor13 k s L r lo)

def MiddleTest13 (stop : StopTest13) : Prop :=
  ∀ k s L b r lo, stop k s L b r lo=true →
    let S := s-k
    let Q := (S+1-2*L)/L
    0<L ∧ 2*L≤S ∧ k+2*L≤b*S+1 ∧ 10^21≤k*Q*(min Q (b*b))^(r-1)

lemma nearStop13_sound {stop : StopTest13} (good : StopSound13 stop) (midTest : MiddleTest13 stop) :
    StopSound13 (nearStop13 stop) := by
  intro n L lo b pre tail f cap nt floors hl cov ok
  let k := factValue pre
  let s := factSigma pre
  let u := factValue tail
  have vv := f.value
  rw [factValue_append_factors] at vv
  change k*u=n at vv
  have ⟨vp,vt,cp⟩ := factValid_append_split f.valid
  have hk : 0<k := factValue_pos_of_valid vp
  have hu : 0<u := factValue_pos_of_valid vt
  have hs : sigma 1 k = s := sigmaFact pre vp
  have defic : s<2*k := f.deficientPrefix nt
  have sumk : k.properDivisors.sum id = s-k := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have pps : ∀ a ∈ tail, a.1.Prime ∧ 0<a.2 :=
    fun a ha => ⟨(f.factors a (List.mem_append_right pre ha)).1,(f.factors a (List.mem_append_right pre ha)).2.2⟩
  have st := (List.pairwise_append.mp f.sorted).2.1
  have hnd : (tail.map Prod.fst).Nodup := by
    apply List.Pairwise.imp (fun {a b : ℕ} => Nat.ne_of_lt)
    simpa [List.pairwise_map] using st
  have card : u.primeFactors.card=tail.length := by
    rw [show u.primeFactors=(tail.map Prod.fst).toFinset from factorSupport pps,List.toFinset_card_of_nodup hnd,List.length_map]
  have hmul : sigma 1 n=s*sigma 1 u := by
    rw [←vv,isMultiplicative_sigma.map_mul_of_coprime cp,hs]
  have sn : 0<s := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  change stop k s L b tail.length (closeFloor13 k s L tail.length lo)=true at ok
  by_cases near : s*sigma 1 u < 2*k*u+L
  · have lem := closeFloor13_le hu sn hl defic.le near
    rw [card] at lem
    exact good f cap nt floors lem cov ok
  · obtain ⟨lp,sLo,kLo,capLo⟩ := midTest k s L b tail.length _ ok
    have ord := st.imp (fun h => Nat.le_of_lt h)
    have hpow : k*u < 10^21 := vv ▸ cap
    have div := Nat.div_mul_le_self (s-k+1-2*L) L
    have sm : (s-k+1-2*L)/L*L+2*L ≤ k.properDivisors.sum id+1 := by omega
    have middle := tailCoverUniform hk lp (min_le_left _ _) (min_le_right _ _) vt cp
      (fun a ha => ⟨floors a ha,(pps a ha).2⟩) ord hpow capLo (sumk ▸ sLo) sm (sumk ▸ kLo) (cov lp)
    change Cover (k*u).properDivisors L ((k*u).properDivisors.sum id-L) at middle
    rw [vv] at middle
    have low : L ≤ n := vv ▸ (show L ≤ k by omega).trans (Nat.le_mul_of_pos_right _ hu)
    have rhs : 2*n+L ≤ sigma 1 n := by
      rw [hmul,←vv]
      simpa only [Nat.mul_assoc] using (Nat.le_of_not_gt near)
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at rhs
    have hhi : n ≤ n.properDivisors.sum id-L := by
      change 2*n+L ≤ n.properDivisors.sum id+n at rhs
      omega
    obtain ⟨T,hT,hv⟩ := middle n low hhi
    exact ⟨f.abundant.pos,T,hT,hv⟩

lemma nearFastStop13_sound : StopSound13 (nearStop13 (fastStop13 prefixBits)) := by
  apply nearStop13_sound
  · intro n L lo b pre tail f cap nt floor hl cov ok
    rw [fastStop13_eq] at ok
    exact stopActual f cap nt floor hl cov ok
  · intro k s L b r lo ok
    unfold fastStop13 at ok
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

end OMA.WeirdThirteen

/- Trial division on a candidate product for the remaining prime powers. -/
namespace OMA.WeirdThirteen
open OMA.WeirdSeven OMA.WeirdSeven.H3

lemma primeDivisor_inFactors {fs : List (ℕ × ℕ)} {p : ℕ}
    (hv : ∀ a∈fs, a.1.Prime ∧ 0<a.2) (hp : p.Prime) (hd : p ∣ factValue fs) :
    p ∈ fs.map Prod.fst := by
  have pos := factValuePos (fun a ha => ⟨(hv a ha).1.two_le,(hv a ha).2⟩)
  have m := hp.mem_primeFactors hd pos.ne'
  rwa [factorSupport hv,List.mem_toFinset] at m

lemma primeDivisor_floor {fs : List (ℕ × ℕ)} {b p : ℕ}
    (hv : ∀ a∈fs, a.1.Prime ∧ 0<a.2) (floor : ∀ a∈fs, b≤a.1)
    (hp : p.Prime) (hd : p ∣ factValue fs) : b≤p := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (primeDivisor_inFactors hv hp hd)
  exact floor a ha

def roughPrimes13 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

private lemma roughPrimes_spec :
    roughPrimes13 = (List.range' 2 508).filter sixPrimeTest := by
  decide +kernel

private lemma trialAtlas : Atlas 2 510 roughPrimes13 := by
  rw [roughPrimes_spec]
  refine ⟨by decide, ?_, (List.pairwise_lt_range' 1 (by decide)).filter _, ?_⟩
  · intro p hp lo hi
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo,hi⟩, (sixPrimeTest_iff (by omega)).mpr hp⟩
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1

/-- Removing at most 72 powers suffices for a positive product below 10²¹. -/
def stripTrial13 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel+1, x => if x % p = 0 then stripTrial13 p fuel (x / p) else x

private lemma stripTrial13_exact {p x : ℕ} (hp : p.Prime) (hn : ¬p ∣ x) {e fuel : ℕ}
    (he : e ≤ fuel) : stripTrial13 p fuel (p^e*x) = x := by
  induction fuel generalizing e with
  | zero => simp [show e=0 by omega,stripTrial13]
  | succ fuel ih =>
    cases e with
    | zero => simp [stripTrial13, Nat.dvd_iff_mod_eq_zero.not.mp hn]
    | succ e =>
      rw [pow_succ',Nat.mul_assoc,stripTrial13,Nat.mul_mod_right,if_pos rfl,
        Nat.mul_div_cancel_left _ hp.pos]
      exact ih (by omega)

def trialLoop13 (b : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], r, P => decide ((max b 510)^r ≤ P ∧ (r=0 → P=1))
  | p::ps, r, P => if P % p = 0 then
      decide (b≤p ∧ 0<r) && trialLoop13 b ps (r-1) (stripTrial13 p 72 P)
    else trialLoop13 b ps r P

def roughTrial13 (b r P : ℕ) : Bool := trialLoop13 b roughPrimes13 r P

private lemma minPowValue {x : ℕ} {fs : List (ℕ×ℕ)}
    (h : ∀ a∈fs, x≤a.1) (hp : ∀ a∈fs, a.1.Prime ∧ 0<a.2) :
    x^fs.length ≤ factValue fs := by
  induction fs with
  | nil => simp [factValue]
  | cons a fs ih =>
    obtain ⟨p,e⟩ := a
    have pe := hp (p,e) (.head _)
    have h1 : p^1 ≤ p^e := Nat.pow_le_pow_right pe.1.pos pe.2
    rw [pow_one] at h1
    simp only [List.length_cons,pow_succ',factValue]
    apply Nat.mul_le_mul ((h _ (.head _)).trans h1)
    exact ih (fun a ha => h a (.tail _ ha)) (fun a ha => hp a (.tail _ ha))

private lemma trialLoop13_sound {lo b : ℕ} {ps : List ℕ} {fs : List (ℕ × ℕ)}
    (A : Atlas lo 510 ps) (primes : ∀ p∈ps, p.Prime)
    (sort : fs.Pairwise (fun a c => a.1<c.1)) (lower : ∀ a∈fs, lo≤a.1)
    (pr : ∀ a∈fs, a.1.Prime ∧ 0<a.2) (floor : ∀ a∈fs, b≤a.1)
    (cap : factValue fs < 10^21) : trialLoop13 b ps fs.length (factValue fs) = true := by
  induction ps generalizing lo fs with
  | nil =>
    have l (a) (ha : a∈fs) : 510≤a.1 := A.head_le (pr a ha).1 (lower a ha)
    exact decide_eq_true ⟨minPowValue (fun a ha => max_le (floor a ha) (l a ha)) pr,
      fun hz => by rw [List.length_eq_zero_iff.mp hz]; rfl⟩
  | cons p ps ih =>
    have pp := primes p (.head _)
    have prip (q) (hq : q∈ps) := primes q (.tail _ hq)
    by_cases div : p∣factValue fs
    · have mem := primeDivisor_inFactors pr pp div
      cases fs with
      | nil => simp at mem
      | cons a fs =>
        obtain ⟨q,e⟩ := a
        have qlo : p≤q := A.head_le (pr (q,e) (.head _)).1 (lower _ (.head _))
        obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
        have phead : p=q := by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact eq.symm
          · have z := (List.pairwise_cons.mp sort).1 t ht
            omega
        subst q
        have sub (t) (ht : t∈fs) := pr t (.tail _ ht)
        have newlow (t) (ht : t∈fs) : p+1≤t.1 := (List.pairwise_cons.mp sort).1 t ht
        have pe := pr (p,e) (.head _)
        have co : ¬p∣factValue fs := by
          intro hd
          have := primeDivisor_floor sub newlow pp hd
          omega
        have valpos := factValuePos (fun a ha => ⟨(sub a ha).1.two_le,(sub a ha).2⟩)
        change p^e*factValue fs < 10^21 at cap
        have emax : e≤72 := by
          by_contra! e'
          have le : 2^73 ≤ p^e := (Nat.pow_le_pow_left pp.two_le _).trans (Nat.pow_le_pow_right pp.pos e')
          have mul := Nat.le_mul_of_pos_right (p^e) valpos
          omega
        rw [trialLoop13, if_pos (Nat.dvd_iff_mod_eq_zero.mp div)]
        simp only [List.length_cons,
          factValue,Nat.succ_sub_one,stripTrial13_exact pp co emax,Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨⟨floor (p,e) (.head _),Nat.zero_lt_succ _⟩,?_⟩
        exact ih A.tail prip (List.pairwise_cons.mp sort).2 newlow sub (fun a ha => floor a (.tail _ ha))
          ((Nat.le_mul_of_pos_left _ (pow_pos pp.pos e)).trans_lt cap)
    · rw [trialLoop13,if_neg (Nat.dvd_iff_mod_eq_zero.not.mp div)]
      apply ih A.tail prip sort _ pr floor cap
      intro a ha
      have ple : p≤a.1 := A.head_le (pr a ha).1 (lower a ha)
      by_contra! low
      have eq : p = a.1 := by omega
      have hit : a.1 ∈ (factValue fs).primeFactors := by
        rw [factorSupport pr]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
      exact div (eq ▸ Nat.dvd_of_mem_primeFactors hit)

lemma roughTrial13_actual {b : ℕ} {fs : List (ℕ×ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1))
    (pr : ∀ a∈fs, a.1.Prime ∧ 0<a.2) (floor : ∀ a∈fs, b≤a.1)
    (cap : factValue fs < 10^21) : roughTrial13 b fs.length (factValue fs) = true := by
  apply trialLoop13_sound trialAtlas _ sort (fun a ha => (pr a ha).1.two_le) pr floor cap
  intro p hp
  rw [roughPrimes_spec] at hp
  obtain ⟨in_range, test⟩ := List.mem_filter.mp hp
  have range := List.mem_range'_1.mp in_range
  exact (sixPrimeTest_iff (by omega)).mp test

lemma Actual.tailPrimeRestrictions {n b : ℕ} {pre tail : List (ℕ×ℕ)}
    (f : Actual n (pre++tail)) (floor : ∀ a∈tail, b≤a.1) :
    Odd (factValue tail) ∧ ∀ p, p.Prime → p ∣ factValue tail → b≤p := by
  have facts := fun a (ha : a∈tail) => f.factors a (List.mem_append_right _ ha)
  refine ⟨?_,fun _ hp hd => primeDivisor_floor (fun a h => ⟨(facts a h).1,(facts a h).2.2⟩) floor hp hd⟩
  have oddProd (t : List (ℕ×ℕ)) (odd : ∀ a∈t, Odd a.1) : Odd (factValue t) := by
    induction t with
    | nil => exact ⟨0,rfl⟩
    | cons a t ih =>
      obtain ⟨q,i⟩ := a
      exact (odd (q,i) (.head _)).pow.mul (ih (fun c hc => odd c (.tail _ hc)))
  exact oddProd tail (fun a h => (facts a h).2.1)

lemma Actual.roughTrial13_ok {n b : ℕ} {pre tail : List (ℕ×ℕ)}
    (f : Actual n (pre++tail)) (hc : n < 10^21) (floor : ∀ a∈tail, b≤a.1) :
    roughTrial13 b tail.length (factValue tail) = true := by
  have val := f.value
  rw [factValue_append_factors] at val
  have pos := factValue_pos_of_valid (factValid_append_split f.valid).1
  apply roughTrial13_actual (List.pairwise_append.mp f.sorted).2.1 _ floor
    ((Nat.le_mul_of_pos_left _ pos).trans_lt (val.trans_lt hc))
  intro a ha
  have h := f.factors a (List.mem_append_right _ ha)
  exact ⟨h.1,h.2.2⟩

end OMA.WeirdThirteen

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

/-- Only multiples of the newly added prime can occur for the first time. -/
def newLowDivs (k k' p L : ℕ) : List ℕ :=
  (((List.range ((L-1)/p)).map fun j => p*(j+1)).filter fun d => k'%d==0 && k%d != 0)

def extendPrefixBits (k k' p L bits : ℕ) : ℕ :=
  if L ≤ p then bits else addLowBits L bits (newLowDivs k k' p L)

lemma extendPrefixBits_witnesses {k k' p L bits : ℕ} (hp : 0<p) (hk' : 0<k')
    (hd : k ∣ k') (h : BitWitnesses k.divisors L bits) :
    BitWitnesses k'.divisors L (extendPrefixBits k k' p L bits) := by
  have sub : k.divisors ⊆ k'.divisors := fun _ hx =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans hd,hk'.ne'⟩
  unfold extendPrefixBits
  split
  · intro z hz hb
    obtain ⟨T,hT,hz'⟩ := h z hz hb
    exact ⟨T,hT.trans sub,hz'⟩
  · have hn : (newLowDivs k k' p L).Nodup :=
      (List.nodup_range.map (f:=fun j : ℕ => p*(j+1)) (fun _ _ he => by
        have eq := Nat.eq_of_mul_eq_mul_left hp he
        omega)).filter _
    have hv {x : ℕ} (hx : x ∈ newLowDivs k k' p L) : k'%x=0 ∧ k%x≠0 := by
      have hb := (List.mem_filter.mp hx).2
      simpa only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] using hb
    have fresh := addLowBits_sound h hn (fun x hx hdv =>
      (hv hx).2 (Nat.mod_eq_zero_of_dvd (Nat.mem_divisors.mp hdv).1))
    intro z hz hb
    obtain ⟨T,hT,hz'⟩ := fresh z hz hb
    refine ⟨T,hT.trans (Finset.union_subset sub ?_),hz'⟩
    intro x hx
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hv (List.mem_toFinset.mp hx)).1,hk'.ne'⟩

def oddExponentCount : List (ℕ×ℕ) → ℕ
  | [] => 0
  | (_,e)::fs => if e%2=1 then oddExponentCount fs + 1 else oddExponentCount fs

lemma oddExponentCount_dvd (fs : List (ℕ×ℕ))
    (ho : ∀ pe ∈ fs, Odd pe.1) : 2 ^ oddExponentCount fs ∣ factSigma fs := by
  induction fs with
  | nil => simp [oddExponentCount,factSigma]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    have ht := ih (fun pe hm => ho pe (List.mem_cons_of_mem _ hm))
    simp only [oddExponentCount,factSigma]
    split
    · rename_i he
      have hp := ho (p,e) (by simp)
      obtain ⟨j,hj⟩ := hp
      have two : 2 ∣ p+1 := ⟨j+1,by dsimp at hj; omega⟩
      have hg := two.trans (succDvdGeomOdd (Nat.odd_iff.mpr he))
      rw [pow_succ,Nat.mul_comm _ 2]
      exact Nat.mul_dvd_mul hg ht
    · exact dvd_mul_of_dvd_right ht _

lemma sigmaTailDvdTwoPow {fs : List (ℕ×ℕ)} {h : ℕ}
    (valid : factValid fs = true) (odd : ∀ pe ∈ fs, Odd pe.1)
    (bound : h ≤ oddExponentCount fs) : 2^h ∣ sigma 1 (factValue fs) := by
  rw [sigmaFact fs valid]
  exact (pow_dvd_pow _ bound).trans (oddExponentCount_dvd fs odd)

end OMA.WeirdThirteen

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

private def evenBases : List (ℕ×ℕ) → List ℕ
  | [] => []
  | (p,e)::fs => if e%2=1 then evenBases fs else p::evenBases fs

private lemma evenBaseProperties (fs : List (ℕ×ℕ)) :
    (evenBases fs).Sublist (fs.map Prod.fst) ∧ (evenBases fs).length + oddExponentCount fs = fs.length := by
  induction fs with
  | nil => simp [evenBases,oddExponentCount]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    rcases ih with ⟨hne,hlen⟩
    by_cases he : e%2=1
    · simpa [evenBases,oddExponentCount,he, Nat.add_assoc] using
        And.intro (hne.cons p) (show (evenBases fs).length+(oddExponentCount fs+1)=fs.length+1 by omega)
    · simpa [evenBases,oddExponentCount,he] using
        And.intro (hne.cons_cons p) (show (evenBases fs).length+1+oddExponentCount fs=fs.length+1 by omega)

private lemma evenBaseCost (fs : List (ℕ×ℕ)) (pos : ∀ x ∈ fs, 0<x.1 ∧ 0<x.2) :
    (fs.map Prod.fst).prod * (evenBases fs).prod ≤ factValue fs := by
  induction fs with
  | nil => simp [factValue,evenBases]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    have ⟨hp,he⟩ := pos (p,e) (by simp)
    have ht := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    by_cases odd : e%2=1
    · simp only [List.map_cons, List.prod_cons, evenBases, if_pos odd, factValue]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (by simpa using (Nat.pow_le_pow_right hp (show 1 ≤ e by exact he))) ht
    · have h2 : 2 ≤ e := by change 0<e at he; omega
      simp only [List.map_cons,List.prod_cons,evenBases,if_neg odd,factValue]
      have eq : p*(fs.map Prod.fst).prod*(p*(evenBases fs).prod)=
          p^2*((fs.map Prod.fst).prod*(evenBases fs).prod) := by ring
      rw [eq]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hp h2) ht

private lemma takeShift (xs : List ℕ) (a j : ℕ) (ord : (a::xs).Pairwise (·≤·))
    (hlen : j ≤ xs.length) : ((a::xs).take j).prod ≤ (xs.take j).prod := by
  induction xs generalizing a j with
  | nil =>
    have hj : j=0 := by simpa using hlen
    simp [hj]
  | cons b xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hb := (List.pairwise_cons.mp ord).1 b (by simp)
      exact Nat.mul_le_mul hb (ih b j (List.pairwise_cons.mp ord).2 (by simpa using hlen))

private lemma takeCostSub {xs ys : List ℕ} (sub : ys.Sublist xs) (ord : xs.Pairwise (·≤·)) :
    (xs.take ys.length).prod ≤ ys.prod := by
  induction sub with
  | slnil => simp
  | cons _ sub ih =>
    exact (takeShift _ _ _ ord sub.length_le).trans (ih (List.pairwise_cons.mp ord).2)
  | cons_cons a _ ih =>
    exact Nat.mul_le_mul_left _ (ih (List.pairwise_cons.mp ord).2)

private lemma prodCostCompare {xs ys : List ℕ} (le : List.Forall₂ (·≤·) xs ys) :
    xs.prod ≤ ys.prod ∧ ∀ i, (xs.take i).prod ≤ (ys.take i).prod := by
  induction le with
  | nil => simp
  | cons hab _ ih =>
    refine ⟨Nat.mul_le_mul hab ih.1,?_⟩
    intro i
    cases i with
    | zero => simp
    | succ i => exact Nat.mul_le_mul hab (ih.2 i)

/-- If all mandatory tail factors and the first j extra factors already exceed
the size budget, fewer than j tail exponents are even. -/
lemma oddCountOfCost {fs : List (ℕ×ℕ)} {mins : List ℕ} {h hi : ℕ}
    (pos : ∀ x ∈ fs, 0<x.1 ∧ 0<x.2) (ord : (fs.map Prod.fst).Pairwise (·≤·))
    (bounds : List.Forall₂ (·≤·) mins (fs.map Prod.fst))
    (hlen : h ≤ fs.length) (size : factValue fs ≤ hi)
    (fail : hi < mins.prod*(mins.take (fs.length-h+1)).prod) : h ≤ oddExponentCount fs := by
  by_contra! hn
  obtain ⟨hsub,hlen'⟩ := evenBaseProperties fs
  let j := fs.length-h+1
  have hj : j ≤ (evenBases fs).length := by dsimp [j]; omega
  have hcost := takeCostSub ((List.take_sublist j (evenBases fs)).trans hsub) ord
  rw [List.length_take,Nat.min_eq_left hj] at hcost
  have ht : ((evenBases fs).take j).prod ≤ (evenBases fs).prod := by
    apply Nat.le_of_dvd (List.prod_pos ?_)
    · exact ⟨_,(List.prod_take_mul_prod_drop (evenBases fs) j).symm⟩
    · intro x hx
      obtain ⟨pe,hpe,rfl⟩ := List.mem_map.mp (hsub.subset hx)
      exact (pos pe hpe).1
  have cmp := prodCostCompare bounds
  have all := (Nat.mul_le_mul cmp.1 ((cmp.2 j).trans (hcost.trans ht))).trans (evenBaseCost fs pos)
  exact Nat.not_lt_of_ge (all.trans size) fail

end OMA.WeirdThirteen

/- A lower bound for the power of two in the divisor sum of the remaining factors. -/
namespace OMA.WeirdThirteen
open ArithmeticFunction OMA.WeirdSeven

def oddFloorProd13 (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => b*oddFloorProd13 (b+2) r

def parityGain13 (b remaining nominal hi : ℕ) : ℕ :=
  match remaining with
  | 0 => 0
  | r+1 => if hi < nominal*b then r+1 else parityGain13 (b+2) r (nominal*b) hi

private lemma parityGain_spec (b r nominal hi : ℕ) :
    let h := parityGain13 b r nominal hi
    h ≤ r ∧ (0 < h → hi < nominal * oddFloorProd13 b (r-h+1)) := by
  induction r generalizing b nominal with
  | zero => simp [parityGain13]
  | succ r ih =>
    dsimp only
    rw [parityGain13]
    split
    next cut => simpa [oddFloorProd13] using cut
    next nocut =>
      obtain ⟨bound,rest⟩ := ih (b+2) (nominal*b)
      refine ⟨by omega,?_⟩
      intro hp
      have h := rest hp
      rw [show r+1-parityGain13 (b+2) r (nominal*b) hi+1 =
          (r-parityGain13 (b+2) r (nominal*b) hi+1)+1 by omega,oddFloorProd13,←Nat.mul_assoc]
      exact h

private lemma oddFloor_le_take {b : ℕ} {fs : List (ℕ×ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (odd : ∀ a∈fs, Odd a.1)
    (floor : ∀ a∈fs, b ≤ a.1) {j : ℕ} (len : j ≤ fs.length) :
    oddFloorProd13 b j ≤ ((fs.map Prod.fst).take j).prod := by
  induction fs generalizing b j with
  | nil => simp_all [oddFloorProd13]
  | cons a fs ih =>
    cases j with
    | zero => simp [oddFloorProd13]
    | succ j =>
      obtain ⟨ord,sort'⟩ := List.pairwise_cons.mp sort
      have low := floor a (.head _)
      have lo (c) (hc : c ∈ fs) : b+2 ≤ c.1 := by
        obtain ⟨k,hk⟩ := odd a (.head _)
        obtain ⟨t,ht⟩ := odd c (.tail _ hc)
        have h := ord c hc
        omega
      simp only [oddFloorProd13,List.map_cons,List.take_succ_cons,List.prod_cons]
      exact Nat.mul_le_mul low (ih sort' (fun c hc => odd c (.tail _ hc)) lo (by simpa using len))

lemma oddFloorProd13_le_rad {b : ℕ} {fs : List (ℕ×ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (odd : ∀ a∈fs, Odd a.1)
    (floor : ∀ a∈fs, b ≤ a.1) :
    oddFloorProd13 b fs.length ≤ (fs.map Prod.fst).prod := by
  have h := oddFloor_le_take sort odd floor (le_refl fs.length)
  rw [List.take_of_length_le (by simp)] at h
  exact h

lemma parityGain13_le_count {b nominal hi : ℕ} {fs : List (ℕ×ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (odd : ∀ a∈fs, Odd a.1)
    (pos : ∀ a∈fs, 0 < a.1 ∧ 0 < a.2) (floor : ∀ a∈fs, b ≤ a.1)
    (rad : nominal ≤ (fs.map Prod.fst).prod) (size : factValue fs ≤ hi) :
    parityGain13 b fs.length nominal hi ≤ oddExponentCount fs := by
  let h := parityGain13 b fs.length nominal hi
  obtain ⟨bound,fail⟩ := parityGain_spec b fs.length nominal hi
  by_cases zero : h=0
  · change h ≤ _
    omega
  have hp : 0 < h := by omega
  have len : fs.length-h+1 ≤ fs.length := by omega
  have lt := fail hp
  have prod := oddFloor_le_take sort odd floor len
  apply oddCountOfCost (mins:=fs.map Prod.fst) pos _ _ bound size (lt.trans_le (Nat.mul_le_mul rad prod))
  · apply List.pairwise_map.mpr
    exact sort.imp fun h => Nat.le_of_lt h
  · exact List.forall₂_same.mpr (fun _ _ => le_rfl)

def adjustMod13 (k s b r : ℕ) : ℕ :=
  s*2^(parityGain13 b r (oddFloorProd13 b r) ((10^21-1)/k))

lemma Actual.parityModulus_dvd {n b nominal hi : ℕ} {pre tail : List (ℕ×ℕ)}
    (f : Actual n (pre++tail)) (floor : ∀ a∈tail, b ≤ a.1)
    (rad : nominal ≤ (tail.map Prod.fst).prod) (size : factValue tail ≤ hi) :
    factSigma pre * 2^(parityGain13 b tail.length nominal hi) ∣ sigma 1 n := by
  obtain ⟨vp,vt,cp⟩ := factValid_append_split f.valid
  have pr := fun a (ha : a∈tail) => f.factors a (List.mem_append_right _ ha)
  have odd := fun a ha => (pr a ha).2.1
  have bound := parityGain13_le_count (List.pairwise_append.mp f.sorted).2.1 odd
    (fun a ha => ⟨(pr a ha).1.pos,(pr a ha).2.2⟩) floor rad size
  have tailDvd := sigmaTailDvdTwoPow vt odd bound
  have val := f.value
  rw [factValue_append_factors] at val
  rw [←val,isMultiplicative_sigma.map_mul_of_coprime cp,sigmaFact pre vp]
  exact Nat.mul_dvd_mul_left _ tailDvd

lemma Actual.adjustMod13_dvd {n b : ℕ} {pre tail : List (ℕ×ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) (floor : ∀ a∈tail, b ≤ a.1) :
    adjustMod13 (factValue pre) (factSigma pre) b tail.length ∣ sigma 1 n := by
  have val := f.value
  rw [factValue_append_factors] at val
  have vp := factValue_pos_of_valid (factValid_append_split f.valid).1
  apply f.parityModulus_dvd floor (oddFloorProd13_le_rad (List.pairwise_append.mp f.sorted).2.1
    (fun a ha => (f.factors a (List.mem_append_right _ ha)).2.1) floor)
  apply (Nat.le_div_iff_mul_le vp).mpr
  rw [Nat.mul_comm,val]
  omega

end OMA.WeirdThirteen

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen

def parityStop13 (bits : ℕ → ℕ → ℕ) (k s L b r lo : ℕ) : Bool :=
  probeStop13 (roughTrial13 b r) (bits k L) k s L b r lo ((10^21-1)/k) (adjustMod13 k s b r)

lemma parityStop13_middle (bits : ℕ → ℕ → ℕ) : MiddleTest13 (parityStop13 bits) := by
  intro k s L b r lo ok
  unfold parityStop13 probeStop13 at ok
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

lemma parityStop13_sound {bits : ℕ → ℕ → ℕ}
    (valid : ∀ {k u L}, 0<k → L≤k*u → ∀ e<L, (bits k L).testBit e=true →
      ∃ T ⊆ (k*u).properDivisors, T.sum id=e) : StopSound13 (parityStop13 bits) := by
  intro n L lo b pre tail a cap nt floors hlow cov ok
  obtain ⟨vp,vt,cp⟩ := factValid_append_split a.valid
  have hk := factValue_pos_of_valid vp
  have ht := factValue_pos_of_valid vt
  have sg := sigmaFact pre vp
  have val := a.value
  rw [factValue_append_factors] at val
  have pp := fun x (hx : x∈tail) => And.intro (floors x hx)
    (a.factors x (List.mem_append_right pre hx)).2.2
  have ord := (List.pairwise_append.mp a.sorted).2.1.imp (fun h => Nat.le_of_lt h)
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have j := a.abundant
    unfold Nat.Abundant at j
    omega
  have mid := parityStop13_middle bits _ _ _ _ _ _ ok
  have lp := mid.1
  have sLo := mid.2.1
  have defic := a.deficientPrefix nt
  have lower : L ≤ factValue pre := by omega
  have lower' := lower.trans (Nat.le_mul_of_pos_right _ ht)
  have yes := a.roughTrial13_ok cap floors
  rw [←val] at cap ab ⊢
  have hi : factValue tail ≤ (10^21-1)/factValue pre :=
    (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
  have sp0 : 0<factSigma pre := by
    rw [←sg,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have sp : 0<adjustMod13 (factValue pre) (factSigma pre) b tail.length := by
    unfold adjustMod13; positivity
  have dv := a.adjustMod13_dvd (val ▸ cap) floors
  rw [←val] at dv
  exact probeStop13_sound hk sg vt cp pp ord cap (fun _ => hlow) hi sp dv yes ab lower'
    (cov lp) (valid hk lower') ok

def fullParity13 (bits : ℕ → ℕ → ℕ) : StopTest13 :=
  stopAM13 (nearStop13 (parityStop13 bits))

lemma fullParity13_sound {bits : ℕ → ℕ → ℕ}
    (valid : ∀ {k u L}, 0<k → L≤k*u → ∀ e<L, (bits k L).testBit e=true →
      ∃ T ⊆ (k*u).properDivisors, T.sum id=e) : StopSound13 (fullParity13 bits) := by
  intro n L lo b pre tail a cap nt floors hlow cov ok
  exact nearStop13_sound (parityStop13_sound valid) (parityStop13_middle bits)
    a cap nt floors hlow cov (stopAM13_actual a cap ok)

lemma fullParity13_prefix : StopSound13 (fullParity13 prefixBits) :=
  fullParity13_sound (fun hk hl => prefixBits_sound hk hl)

end OMA.WeirdThirteen

open ArithmeticFunction OMA.WeirdSeven

namespace OMA.WeirdThirteen

/-- A repaired prefix, its coverage threshold, and the size of the subset-sum calculation. -/
structure RepairSeed where
  factors : List (ℕ × ℕ)
  lower : ℕ
  count : ℕ
deriving DecidableEq

private def repairBits : List ℕ → ℕ
  | [] => 1
  | d::ds => let b := repairBits ds; b ||| (b <<< d)

private lemma repairBitSum {ds : List ℕ} {z : ℕ}
    (hd : ds.Nodup) (hb : (repairBits ds).testBit z = true) :
    ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have h := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hd
    simp only [repairBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with hold | ⟨hle,hnew⟩
    · obtain ⟨T,hs,hv⟩ := ih hnd hold
      exact ⟨T, hs.trans (by simp), hv⟩
    · obtain ⟨T,hs,hv⟩ := ih hnd hnew
      have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hs h))
      refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hs, ?_⟩
      rw [Finset.sum_insert hf, id_eq, hv]
      omega

private def repairDivs (fs : List (ℕ×ℕ)) :=
  ((firstFourDivList fs).filter (· < factValue fs)).insertionSort (· ≤ ·)

def RepairSeed.ok (c : RepairSeed) : Bool :=
  let n := factValue c.factors
  let all := repairDivs c.factors
  let ds := all.take c.count
  let rem := all.drop c.count
  let H := ds.sum-c.lower
  let W := H-c.lower+1
  factValid c.factors && decide (c.lower ≤ H) && decide ds.Nodup &&
    decide ((repairBits ds >>> c.lower) % 2^W = 2^W-1) &&
    decide rem.Nodup && rem.all (fun d => decide (d ∉ ds)) &&
    coverGaps W rem && all.all (fun d => decide (n % d = 0 ∧ d < n)) &&
    decide (factSigma c.factors = n + c.lower + H + rem.sum)

lemma RepairSeed.sound (c : RepairSeed) (ok : c.ok = true) :
    GrowCover (factValue c.factors) c.lower := by
  let n := factValue c.factors
  let all := repairDivs c.factors
  let ds := all.take c.count
  let rem := all.drop c.count
  let H := ds.sum-c.lower
  let W := H-c.lower+1
  change (factValid c.factors && decide (c.lower ≤ H) && decide ds.Nodup &&
    decide ((repairBits ds >>> c.lower) % 2^W = 2^W-1) &&
    decide rem.Nodup && rem.all (fun d => decide (d ∉ ds)) &&
    coverGaps W rem && all.all (fun d => decide (n % d = 0 ∧ d < n)) &&
    decide (factSigma c.factors = n + c.lower + H + rem.sum)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv,hLH⟩,hd⟩,hbits⟩,hnd⟩,hf⟩,hg⟩,hdiv⟩,hsum⟩ := ok
  have hbase : Cover ds.toFinset c.lower H := by
    intro z hl hh
    apply repairBitSum hd
    have h := congrArg (fun a : ℕ => a.testBit (z-c.lower)) hbits
    have hidx : z-c.lower < W := by dsimp [W]; omega
    simpa [hidx, show c.lower + (z-c.lower) = z by omega] using h
  have hcover := hbase.extendList hLH rem hnd (fun d h hmem =>
    (of_decide_eq_true (List.all_eq_true.mp hf d h)) (List.mem_toFinset.mp hmem)) hg
  have hsub : ds.toFinset ∪ rem.toFinset ⊆ n.properDivisors := by
    intro d hd
    have hm : d ∈ ds ++ rem := by simpa using hd
    change d ∈ all.take c.count ++ all.drop c.count at hm
    rw [List.take_append_drop] at hm
    obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp hdiv d hm)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1,h2⟩
  have he := sigmaFact c.factors hv
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
  change n.properDivisors.sum id + n = factSigma c.factors at he
  change Cover n.properDivisors c.lower (n.properDivisors.sum id-c.lower)
  rw [show n.properDivisors.sum id-c.lower = H+rem.sum by omega]
  exact hcover.mono hsub

end OMA.WeirdThirteen

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdThirteen
namespace SeedKernel

private def seedBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
      let bits := seedBits ds
      bits ||| (bits <<< d)

private lemma seedBits_sound {ds : List ℕ} (hd : ds.Nodup) {z : ℕ}
    (hz : (seedBits ds).testBit z = true) : ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, Finset.empty_subset _, by simp [he]⟩
  | cons d ds ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hnd⟩
    simp only [seedBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with hold | ⟨hle, hnew⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hold
      exact ⟨T, hs.trans (by simp), hsum⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hnew
      have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hs h))
      refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hs, ?_⟩
      rw [Finset.sum_insert hf, id_eq, hsum]
      omega

private lemma seedCover_by_bits (ds : List ℕ) (L H : ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1) :
    Cover ds.toFinset L H := by
  intro z hL hH
  apply seedBits_sound hd
  have hv := congrArg (fun w : ℕ => w.testBit (z-L)) hb
  have hindex : z-L < H-L+1 := by omega
  simpa [hindex, show L + (z-L) = z by omega] using hv

private lemma baseCoverFromLists (n L H : ℕ) (ds extra : List ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1)
    (hLH : L ≤ H) (hex : extra.Nodup)
    (hf : (extra.all fun a => decide (a ∉ ds)) = true)
    (hg : coverGaps (H-L+1) extra = true)
    (hdiv : ((ds ++ extra).all fun d => decide (n % d = 0 ∧ d < n)) = true) :
    Cover n.properDivisors L (H + extra.sum) := by
  apply ((seedCover_by_bits ds L H hd hb).extendList hLH extra hex
    (fun a ha hmem => (of_decide_eq_true <| List.all_eq_true.mp hf a ha) (List.mem_toFinset.mp hmem)) hg).mono
  intro d h
  have hh : d ∈ ds ++ extra := by simpa using h
  obtain ⟨hmod, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hdiv d hh)
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩


private def seedPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private lemma seedPrimes_checked :
    seedPrimes.all (fun p => decide p.Prime) = true := by decide +kernel

private def seedFactValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: fs =>
      seedPrimes.contains p && (p.gcd (factValue fs) == 1) && seedFactValid fs

private lemma seedFactValid_sound {fs : List (ℕ × ℕ)}
    (checked : seedFactValid fs = true) : factValid fs = true := by
  induction fs with
  | nil => rfl
  | cons factor fs ih =>
    obtain ⟨p, e⟩ := factor
    simp only [seedFactValid, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at checked
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨of_decide_eq_true (List.all_eq_true.mp seedPrimes_checked p checked.1.1),
      checked.1.2⟩, ih checked.2⟩

private def seedGrowTest (p e : ℕ) (fs : List (ℕ × ℕ)) (L : ℕ) : Bool :=
  let m := p^e * factValue fs
  let S := geom p e * factSigma fs - m
  let xs := firstFourShellList p e fs
  seedFactValid ((p,e)::fs) && decide (1 ≤ L ∧ 2*L ≤ S) &&
    coverGaps (S - 2*L + 1) xs && decide (p*m ≤ 2*(S - 2*L + 1 + xs.sum))

private lemma seedGrowTest_sound {p e L : ℕ} {fs : List (ℕ × ℕ)}
    (ht : seedGrowTest p e fs L = true) : GrowSeed (p^e * factValue fs) p L := by
  simp only [seedGrowTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hv,hlo⟩,hg⟩,hhi⟩ := ht
  have hv := seedFactValid_sound hv
  have hsig := sigmaFact ((p,e)::fs) hv
  simp only [factValue, factSigma] at hsig
  have hsum : (p^e*factValue fs).properDivisors.sum id =
      geom p e * factSigma fs - p^e * factValue fs := by
    rw [← hsig, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hprime,hcop⟩,hf⟩ := hv
  have hnot := hprime.coprime_iff_not_dvd.mp hcop
  obtain ⟨hnd,hshell⟩ := firstFourShellList_spec p e hf
  unfold GrowSeed
  rw [hsum]
  refine ⟨hlo.1, hlo.2, firstFourShellList p e fs, hnd, ?_, hg, hhi⟩
  intro x hx
  have hxs : x ∈ raiseShell p e (factValue fs) := hshell ▸ List.mem_toFinset.mpr hx
  exact ⟨raiseShell_union hprime hnot ▸ Finset.mem_union_right _ hxs,
    fun hxold => Finset.disjoint_left.mp (raiseShell_disjoint hprime hnot) hxold hxs⟩



structure Row where
  fs : List (ℕ × ℕ)
  L : ℕ
  cut : ℕ

def properList (fs : List (ℕ × ℕ)) : List ℕ :=
  ((firstFourDivList fs).filter (· < factValue fs)).insertionSort (· ≤ ·)

def baseOK (r : Row) : Bool :=
  let n := factValue r.fs
  let ds := (properList r.fs).take r.cut
  let rest := (properList r.fs).drop r.cut
  let H := ds.sum-r.L
  decide (seedFactValid r.fs = true ∧ 0 < n ∧ r.L ≤ H ∧ ds.Nodup ∧ rest.Nodup) &&
    decide ((seedBits ds >>> r.L) % (2^(H-r.L+1)) = 2^(H-r.L+1)-1) &&
    (rest.all fun a => decide (a ∉ ds)) && coverGaps (H-r.L+1) rest &&
    ((ds++rest).all fun a => decide (n%a = 0 ∧ a<n)) &&
    decide (H+rest.sum = factSigma r.fs-n-r.L)

def rowOK (r : Row) : Bool := baseOK r && r.fs.all fun pe =>
  let others := r.fs.erase pe
  decide (factValue r.fs = pe.1^pe.2*factValue others) && seedGrowTest pe.1 pe.2 others r.L

private lemma checkedBase {r : Row} (ok : baseOK r = true) :
    0 < factValue r.fs ∧ GrowCover (factValue r.fs) r.L := by
  unfold baseOK at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨valid,hn,hLR,nd,restNd⟩,bits⟩,fresh⟩,gaps⟩,divs⟩,hs⟩ := ok
  have cover := baseCoverFromLists _ _ _ _ _ nd bits hLR restNd fresh gaps divs
  have sig := sigmaFact r.fs (seedFactValid_sound valid)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at sig
  refine ⟨hn,?_⟩
  unfold GrowCover
  rw [hs] at cover
  simpa only [← sig, Nat.add_sub_cancel, id_eq] using cover

private abbrev Aligned (fs gs : List (ℕ × ℕ)) :=
  List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) fs gs

private def extraValue : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ
  | (p,e)::xs, (_,f)::ys => p^(f-e) * extraValue xs ys
  | _, _ => 1

private lemma extra_spec {fs gs : List (ℕ × ℕ)} (h : Aligned fs gs) :
    extraValue fs gs * factValue fs = factValue gs := by
  induction h with
  | nil => rfl
  | @cons x y xs ys hxy h ih =>
    obtain ⟨p,e⟩ := x
    obtain ⟨q,f⟩ := y
    obtain ⟨rfl,hle,_⟩ := hxy
    change p^(f-e) * extraValue xs ys * (p^e*factValue xs) = p^f*factValue ys
    rw [← ih, show f=e+(f-e) by omega, pow_add, Nat.add_sub_cancel_left]
    ac_rfl

private lemma growAligned {fs gs : List (ℕ × ℕ)} {m k L : ℕ} (h : Aligned fs gs)
    (seeds : ∀ x∈fs, GrowSeed m x.1 L) (hk : 0<k) (hd : m ∣ k) (base : GrowCover k L) :
    GrowCover (extraValue fs gs*k) L := by
  induction h generalizing k with
  | nil => simpa [extraValue] using base
  | @cons x y xs ys hxy h ih =>
    obtain ⟨p,e⟩ := x
    obtain ⟨q,f⟩ := y
    obtain ⟨rfl,hle,hp⟩ := hxy
    have raised := (seeds (p,e) (.head _)).raiseMany hp hk hd base (f-e)
    have result := ih (fun z hz => seeds z (.tail _ hz)) (Nat.mul_pos (pow_pos hp _) hk)
      (hd.trans (dvd_mul_left _ _)) raised
    simpa only [extraValue, mul_comm, mul_left_comm, mul_assoc] using result

def applyRow? (r : Row) (gs : List (ℕ × ℕ)) : Option ℕ :=
  if Aligned r.fs gs then some r.L else none

lemma applyRow_sound {r : Row} {gs L} (ok : rowOK r = true) (found : applyRow? r gs = some L) :
    GrowCover (factValue gs) L := by
  simp only [applyRow?] at found
  split at found
  next aligned =>
    obtain rfl := Option.some.inj found
    simp only [rowOK, Bool.and_eq_true] at ok
    obtain ⟨b,all⟩ := ok
    obtain ⟨hp,base⟩ := checkedBase b
    have seeds (x : ℕ × ℕ) (hx : x ∈ r.fs) : GrowSeed (factValue r.fs) x.1 r.L := by
      have h := List.all_eq_true.mp all x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      exact seedGrowTest_sound h.2
    exact extra_spec aligned ▸ growAligned aligned seeds hp dvd_rfl base
  next => simp at found

end SeedKernel
end OMA.WeirdThirteen

namespace OMA.WeirdThirteen
open OMA.WeirdSeven

/- These seed certificates retain only rows used by the thirteen-factor search.
Every retained row and every use of it is checked by the kernel. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
section


private def initialBucket0Batch0 : List (ℕ × SeedKernel.Row) := [
  (543247273,⟨[(3,2),(5,1),(23,1),(41,1)],35,8⟩),
  (543278505,⟨[(3,2),(7,1),(11,1),(41,1)],27,8⟩),
  (543278749,⟨[(3,2),(7,1),(13,1),(29,1)],28,8⟩),
  (811681189,⟨[(3,2),(5,1),(11,1),(37,1)],23,8⟩),
  (811780253,⟨[(3,2),(11,1),(17,1),(29,1)],36,9⟩),
  (1348650647,⟨[(3,3),(11,1),(13,1),(23,1)],30,8⟩),
  (35175716795,⟨[(3,1),(5,1),(11,1),(47,1),(59,1)],47,10⟩),
  (35175844773,⟨[(3,1),(5,1),(19,1),(23,1),(37,1)],68,11⟩)]

private def initialBucket0Batch0_ok : PLift (initialBucket0Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket0 : List (ℕ × SeedKernel.Row) := initialBucket0Batch0

private def initialBucket0_ok : PLift (initialBucket0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket0, initialBucket0Batch0_ok.down]

private def initialBucket1Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809759,⟨[(3,1),(5,1),(7,1),(31,1)],18,9⟩),
  (543245993,⟨[(3,2),(5,1),(13,1),(41,1)],36,8⟩),
  (543280031,⟨[(3,2),(7,1),(23,1),(31,1)],50,9⟩),
  (811813011,⟨[(3,3),(13,1),(17,1),(19,1)],39,8⟩),
  (1080249245,⟨[(3,3),(13,1),(23,1),(29,1)],59,9⟩),
  (35175911081,⟨[(3,1),(5,1),(23,1),(29,1),(41,1)],82,10⟩),
  (35179908777,⟨[(3,1),(7,1),(11,1),(29,1),(41,1)],101,11⟩),
  (35188328607,⟨[(3,1),(11,1),(13,1),(17,1),(31,1)],39,8⟩)]

private def initialBucket1Batch0_ok : PLift (initialBucket1Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket1 : List (ℕ × SeedKernel.Row) := initialBucket1Batch0

private def initialBucket1_ok : PLift (initialBucket1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket1, initialBucket1Batch0_ok.down]

private def initialBucket2Batch0 : List (ℕ × SeedKernel.Row) := [
  (543247275,⟨[(3,2),(5,1),(23,1),(43,1)],35,8⟩),
  (543278507,⟨[(3,2),(7,1),(11,1),(43,1)],27,8⟩),
  (543278751,⟨[(3,2),(7,1),(13,1),(31,1)],37,9⟩),
  (543377815,⟨[(3,2),(13,1),(19,1),(23,1)],51,9⟩),
  (811780255,⟨[(3,3),(11,1),(17,1),(31,1)],26,9⟩),
  (1348585623,⟨[(3,2),(7,1),(17,1),(23,1)],16,9⟩),
  (1885456017,⟨[(3,2),(7,1),(13,1),(17,1)],16,7⟩),
  (35175716797,⟨[(3,1),(5,1),(11,1),(47,1),(61,1)],47,10⟩)]

private def initialBucket2Batch0_ok : PLift (initialBucket2Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket2 : List (ℕ × SeedKernel.Row) := initialBucket2Batch0

private def initialBucket2_ok : PLift (initialBucket2.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket2, initialBucket2Batch0_ok.down]

private def initialBucket3Batch0 : List (ℕ × SeedKernel.Row) := [
  (543245995,⟨[(3,2),(5,1),(13,1),(43,1)],36,9⟩),
  (543246483,⟨[(3,2),(5,1),(17,1),(19,1)],12,6⟩),
  (811682717,⟨[(3,2),(5,1),(23,1),(29,1)],23,8⟩),
  (811713949,⟨[(3,2),(7,1),(11,1),(29,1)],27,9⟩),
  (811714193,⟨[(3,2),(7,1),(13,1),(17,1)],16,7⟩),
  (1348553111,⟨[(3,2),(5,1),(19,1),(23,1)],12,7⟩),
  (35175911083,⟨[(3,1),(5,1),(23,1),(29,1),(43,1)],110,10⟩),
  (35179908779,⟨[(3,1),(7,1),(11,1),(29,1),(43,1)],60,9⟩)]

private def initialBucket3Batch0_ok : PLift (initialBucket3Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket3 : List (ℕ × SeedKernel.Row) := initialBucket3Batch0

private def initialBucket3_ok : PLift (initialBucket3.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket3, initialBucket3Batch0_ok.down]

private def initialBucket4Batch0 : List (ℕ × SeedKernel.Row) := [
  (811681193,⟨[(3,2),(5,1),(11,1),(41,1)],23,8⟩),
  (811681437,⟨[(3,2),(5,1),(13,1),(29,1)],12,7⟩),
  (1885456019,⟨[(3,1),(7,1),(13,1),(19,1)],19,7⟩),
  (35175844777,⟨[(3,1),(5,1),(19,1),(23,1),(41,1)],72,10⟩)]

private def initialBucket4Batch0_ok : PLift (initialBucket4Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket4 : List (ℕ × SeedKernel.Row) := initialBucket4Batch0

private def initialBucket4_ok : PLift (initialBucket4.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket4, initialBucket4Batch0_ok.down]

private def initialBucket5Batch0 : List (ℕ × SeedKernel.Row) := [
  (543345061,⟨[(3,2),(11,1),(19,1),(37,1)],36,8⟩),
  (811682719,⟨[(3,2),(5,1),(23,1),(31,1)],23,8⟩),
  (811713951,⟨[(3,2),(7,1),(11,1),(31,1)],27,8⟩),
  (811714195,⟨[(3,1),(7,1),(13,1),(19,1)],19,7⟩),
  (811813015,⟨[(3,3),(13,1),(17,1),(23,1)],39,8⟩),
  (1080150429,⟨[(3,2),(7,1),(19,1),(29,1)],19,9⟩),
  (1080215699,⟨[(3,2),(11,1),(17,1),(19,1)],36,9⟩),
  (2153891217,⟨[(3,2),(7,1),(11,1),(17,1)],7,5⟩)]

private def initialBucket5Batch0_ok : PLift (initialBucket5Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket5Batch1 : List (ℕ × SeedKernel.Row) := [
  (35175749557,⟨[(3,1),(5,1),(13,1),(47,1),(53,1)],50,9⟩),
  (35180039077,⟨[(3,1),(7,1),(19,1),(23,1),(37,1)],76,10⟩),
  (35188328855,⟨[(3,1),(11,1),(13,1),(19,1),(23,1)],42,8⟩)]

private def initialBucket5Batch1_ok : PLift (initialBucket5Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket5 : List (ℕ × SeedKernel.Row) := initialBucket5Batch0 ++ initialBucket5Batch1

private def initialBucket5_ok : PLift (initialBucket5.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket5, List.all_append, initialBucket5Batch0_ok.down, initialBucket5Batch1_ok.down]

private def initialBucket6Batch0 : List (ℕ × SeedKernel.Row) := [
  (811681439,⟨[(3,2),(5,1),(13,1),(31,1)],12,7⟩),
  (811780503,⟨[(3,3),(11,1),(19,1),(23,1)],26,7⟩),
  (1080149393,⟨[(3,2),(7,1),(11,1),(17,1)],7,5⟩),
  (1616988311,⟨[(3,2),(5,1),(17,1),(23,1)],12,6⟩),
  (35175844779,⟨[(3,1),(5,1),(19,1),(23,1),(43,1)],57,9⟩)]

private def initialBucket6Batch0_ok : PLift (initialBucket6Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket6 : List (ℕ × SeedKernel.Row) := initialBucket6Batch0

private def initialBucket6_ok : PLift (initialBucket6.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket6, initialBucket6Batch0_ok.down]

private def initialBucket7Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809765,⟨[(3,1),(5,1),(7,1),(37,1)],108,11⟩),
  (274810253,⟨[(3,1),(5,1),(11,1),(13,1)],11,7⟩),
  (543246487,⟨[(3,2),(5,1),(17,1),(23,1)],12,6⟩),
  (543280037,⟨[(3,2),(7,1),(23,1),(37,1)],19,7⟩),
  (1080150431,⟨[(3,3),(7,1),(19,1),(31,1)],46,9⟩),
  (35179908783,⟨[(3,1),(7,1),(11,1),(29,1),(47,1)],104,11⟩)]

private def initialBucket7Batch0_ok : PLift (initialBucket7Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket7 : List (ℕ × SeedKernel.Row) := initialBucket7Batch0

private def initialBucket7_ok : PLift (initialBucket7.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket7, initialBucket7Batch0_ok.down]

private def initialBucket8Batch0 : List (ℕ × SeedKernel.Row) := [
  (543278757,⟨[(3,2),(7,1),(13,1),(37,1)],37,9⟩),
  (543377821,⟨[(3,2),(13,1),(19,1),(29,1)],64,9⟩),
  (811879325,⟨[(3,3),(17,1),(23,1),(29,1)],35,8⟩),
  (1080149395,⟨[(3,2),(7,1),(11,1),(19,1)],7,7⟩),
  (1348749719,⟨[(3,2),(17,1),(19,1),(23,1)],66,10⟩)]

private def initialBucket8Batch0_ok : PLift (initialBucket8Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket8 : List (ℕ × SeedKernel.Row) := initialBucket8Batch0

private def initialBucket8_ok : PLift (initialBucket8.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket8, initialBucket8Batch0_ok.down]

private def initialBucket9Batch0 : List (ℕ × SeedKernel.Row) := [
  (811714199,⟨[(3,2),(7,1),(13,1),(23,1)],19,7⟩),
  (1080215703,⟨[(3,3),(11,1),(17,1),(23,1)],26,7⟩),
  (1348553117,⟨[(3,2),(5,1),(19,1),(29,1)],27,8⟩),
  (1617086097,⟨[(3,2),(11,1),(13,1),(17,1)],36,8⟩),
  (35175911333,⟨[(3,1),(5,1),(23,1),(31,1),(37,1)],83,9⟩)]

private def initialBucket9Batch0_ok : PLift (initialBucket9Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket9 : List (ℕ × SeedKernel.Row) := initialBucket9Batch0

private def initialBucket9_ok : PLift (initialBucket9.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket9, initialBucket9Batch0_ok.down]

private def initialBucket10Batch0 : List (ℕ × SeedKernel.Row) := [
  (543344273,⟨[(3,2),(11,1),(13,1),(17,1)],36,8⟩),
  (543377823,⟨[(3,2),(13,1),(19,1),(31,1)],79,10⟩),
  (811879327,⟨[(3,3),(17,1),(23,1),(31,1)],66,9⟩),
  (35175844783,⟨[(3,1),(5,1),(19,1),(23,1),(47,1)],65,9⟩)]

private def initialBucket10Batch0_ok : PLift (initialBucket10Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket10 : List (ℕ × SeedKernel.Row) := initialBucket10Batch0

private def initialBucket10_ok : PLift (initialBucket10.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket10, initialBucket10Batch0_ok.down]

private def initialBucket11Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809769,⟨[(3,1),(5,1),(7,1),(41,1)],18,9⟩),
  (274810257,⟨[(3,1),(5,1),(11,1),(17,1)],14,7⟩),
  (543280041,⟨[(3,2),(7,1),(23,1),(41,1)],60,10⟩),
  (811682725,⟨[(3,2),(5,1),(23,1),(37,1)],35,8⟩),
  (811713957,⟨[(3,2),(7,1),(11,1),(37,1)],27,8⟩),
  (811813021,⟨[(3,3),(13,1),(17,1),(29,1)],36,8⟩),
  (1617086099,⟨[(3,3),(11,1),(13,1),(19,1)],19,7⟩),
  (35188328861,⟨[(3,1),(11,1),(13,1),(19,1),(29,1)],39,8⟩)]

private def initialBucket11Batch0_ok : PLift (initialBucket11Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket11 : List (ℕ × SeedKernel.Row) := initialBucket11Batch0

private def initialBucket11_ok : PLift (initialBucket11.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket11, initialBucket11Batch0_ok.down]

private def initialBucket12Batch0 : List (ℕ × SeedKernel.Row) := [
  (543278761,⟨[(3,2),(7,1),(13,1),(41,1)],37,9⟩),
  (543344275,⟨[(3,2),(11,1),(13,1),(19,1)],39,9⟩),
  (811681445,⟨[(3,3),(5,1),(13,1),(37,1)],12,7⟩),
  (811780509,⟨[(3,2),(11,1),(19,1),(29,1)],36,8⟩),
  (1080149399,⟨[(3,2),(7,1),(11,1),(23,1)],7,7⟩),
  (35175811479,⟨[(3,1),(5,1),(17,1),(19,1),(23,1)],54,9⟩)]

private def initialBucket12Batch0_ok : PLift (initialBucket12Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket12 : List (ℕ × SeedKernel.Row) := initialBucket12Batch0

private def initialBucket12_ok : PLift (initialBucket12.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket12, initialBucket12Batch0_ok.down]

private def initialBucket13Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809771,⟨[(3,1),(5,1),(7,1),(43,1)],18,9⟩),
  (274810259,⟨[(3,1),(5,1),(11,1),(19,1)],14,7⟩),
  (543246493,⟨[(3,2),(5,1),(17,1),(29,1)],12,7⟩),
  (811781791,⟨[(3,3),(11,1),(29,1),(31,1)],27,7⟩),
  (811813023,⟨[(3,3),(13,1),(17,1),(31,1)],47,9⟩),
  (1617021075,⟨[(3,2),(7,1),(17,1),(19,1)],16,8⟩),
  (35175911337,⟨[(3,1),(5,1),(23,1),(31,1),(41,1)],87,10⟩),
  (35188328863,⟨[(3,1),(11,1),(13,1),(19,1),(31,1)],42,8⟩)]

private def initialBucket13Batch0_ok : PLift (initialBucket13Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket13 : List (ℕ × SeedKernel.Row) := initialBucket13Batch0

private def initialBucket13_ok : PLift (initialBucket13.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket13, initialBucket13Batch0_ok.down]

private def initialBucket14Batch0 : List (ℕ × SeedKernel.Row) := [
  (543278763,⟨[(3,2),(7,1),(13,1),(43,1)],37,8⟩),
  (543279251,⟨[(3,2),(7,1),(17,1),(19,1)],16,8⟩),
  (811715485,⟨[(3,2),(7,1),(23,1),(29,1)],19,9⟩),
  (811780511,⟨[(3,3),(11,1),(19,1),(31,1)],27,7⟩),
  (1348585879,⟨[(3,2),(7,1),(19,1),(23,1)],19,8⟩),
  (35175912619,⟨[(3,1),(5,1),(23,1),(41,1),(43,1)],146,10⟩),
  (35179910315,⟨[(3,1),(7,1),(11,1),(41,1),(43,1)],39,8⟩)]

private def initialBucket14Batch0_ok : PLift (initialBucket14Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket14 : List (ℕ × SeedKernel.Row) := initialBucket14Batch0

private def initialBucket14_ok : PLift (initialBucket14.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket14, initialBucket14Batch0_ok.down]

private def initialBucket15Batch0 : List (ℕ × SeedKernel.Row) := [
  (543246495,⟨[(3,2),(5,1),(17,1),(31,1)],12,7⟩),
  (811713961,⟨[(3,2),(7,1),(11,1),(41,1)],27,8⟩),
  (811714205,⟨[(3,3),(7,1),(13,1),(29,1)],19,7⟩),
  (1080215709,⟨[(3,2),(11,1),(17,1),(29,1)],36,9⟩),
  (35175911339,⟨[(3,1),(5,1),(23,1),(31,1),(43,1)],92,10⟩)]

private def initialBucket15Batch0_ok : PLift (initialBucket15Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket15 : List (ℕ × SeedKernel.Row) := initialBucket15Batch0

private def initialBucket15_ok : PLift (initialBucket15.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket15, initialBucket15Batch0_ok.down]

private def initialBucket16Batch0 : List (ℕ × SeedKernel.Row) := [
  (543344279,⟨[(3,2),(11,1),(13,1),(23,1)],42,9⟩),
  (811681449,⟨[(3,3),(5,1),(13,1),(41,1)],12,7⟩),
  (811715487,⟨[(3,3),(7,1),(23,1),(31,1)],19,6⟩),
  (1080248467,⟨[(3,3),(13,1),(17,1),(19,1)],39,8⟩),
  (35175813801,⟨[(3,1),(5,1),(17,1),(37,1),(41,1)],81,10⟩),
  (35175844789,⟨[(3,1),(5,1),(19,1),(23,1),(53,1)],68,10⟩)]

private def initialBucket16Batch0_ok : PLift (initialBucket16Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket16 : List (ℕ × SeedKernel.Row) := initialBucket16Batch0

private def initialBucket16_ok : PLift (initialBucket16.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket16, initialBucket16Batch0_ok.down]

private def initialBucket17Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809775,⟨[(3,1),(5,1),(7,1),(47,1)],18,9⟩),
  (274810263,⟨[(3,1),(5,1),(11,1),(23,1)],26,8⟩),
  (811714207,⟨[(3,3),(7,1),(13,1),(31,1)],19,7⟩),
  (811813271,⟨[(3,3),(13,1),(19,1),(23,1)],39,9⟩),
  (2153891473,⟨[(3,2),(7,1),(13,1),(17,1)],16,7⟩),
  (35180005783,⟨[(3,1),(7,1),(17,1),(19,1),(23,1)],57,9⟩)]

private def initialBucket17Batch0_ok : PLift (initialBucket17Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket17 : List (ℕ × SeedKernel.Row) := initialBucket17Batch0

private def initialBucket17_ok : PLift (initialBucket17.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket17, initialBucket17Batch0_ok.down]

private def initialBucket18Batch0 : List (ℕ × SeedKernel.Row) := [
  (274843021,⟨[(3,1),(7,1),(11,1),(13,1)],31,9⟩),
  (543279255,⟨[(3,2),(7,1),(17,1),(23,1)],16,9⟩),
  (811681939,⟨[(3,2),(5,1),(17,1),(19,1)],12,6⟩),
  (1080118173,⟨[(3,2),(5,1),(23,1),(29,1)],23,8⟩),
  (1080149405,⟨[(3,2),(7,1),(11,1),(29,1)],27,9⟩),
  (1080149649,⟨[(3,2),(7,1),(13,1),(17,1)],16,7⟩),
  (1616988567,⟨[(3,2),(5,1),(19,1),(23,1)],12,7⟩),
  (35175811485,⟨[(3,1),(5,1),(17,1),(19,1),(29,1)],32,9⟩)]

private def initialBucket18Batch0_ok : PLift (initialBucket18Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket18Batch1 : List (ℕ × SeedKernel.Row) := [
  (35175813803,⟨[(3,1),(5,1),(17,1),(37,1),(43,1)],83,10⟩)]

private def initialBucket18Batch1_ok : PLift (initialBucket18Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket18 : List (ℕ × SeedKernel.Row) := initialBucket18Batch0 ++ initialBucket18Batch1

private def initialBucket18_ok : PLift (initialBucket18.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket18, List.all_append, initialBucket18Batch0_ok.down, initialBucket18Batch1_ok.down]

private def initialBucket19Batch0 : List (ℕ × SeedKernel.Row) := [
  (543246743,⟨[(3,2),(5,1),(19,1),(23,1)],12,7⟩),
  (811912093,⟨[(3,3),(19,1),(23,1),(29,1)],45,8⟩),
  (1080116893,⟨[(3,2),(5,1),(13,1),(29,1)],12,7⟩),
  (35175812767,⟨[(3,1),(5,1),(17,1),(29,1),(31,1)],59,9⟩)]

private def initialBucket19Batch0_ok : PLift (initialBucket19Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket19 : List (ℕ × SeedKernel.Row) := initialBucket19Batch0

private def initialBucket19_ok : PLift (initialBucket19.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket19, initialBucket19Batch0_ok.down]

private def initialBucket20Batch0 : List (ℕ × SeedKernel.Row) := [
  (1080118175,⟨[(3,2),(5,1),(23,1),(31,1)],23,8⟩),
  (1080149407,⟨[(3,2),(7,1),(11,1),(31,1)],27,8⟩),
  (1080149651,⟨[(3,1),(7,1),(13,1),(19,1)],19,7⟩),
  (1080248471,⟨[(3,3),(13,1),(17,1),(23,1)],39,8⟩),
  (1348651155,⟨[(3,2),(11,1),(17,1),(19,1)],36,9⟩),
  (35175811487,⟨[(3,1),(5,1),(17,1),(19,1),(31,1)],31,9⟩),
  (35179941797,⟨[(3,1),(7,1),(13,1),(31,1),(37,1)],37,9⟩)]

private def initialBucket20Batch0_ok : PLift (initialBucket20Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket20 : List (ℕ × SeedKernel.Row) := initialBucket20Batch0

private def initialBucket20_ok : PLift (initialBucket20.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket20, initialBucket20Batch0_ok.down]

private def initialBucket21Batch0 : List (ℕ × SeedKernel.Row) := [
  (543246501,⟨[(3,2),(5,1),(17,1),(37,1)],40,8⟩),
  (543345565,⟨[(3,2),(11,1),(23,1),(29,1)],59,9⟩),
  (1080116895,⟨[(3,2),(5,1),(13,1),(31,1)],12,7⟩),
  (1080215959,⟨[(3,3),(11,1),(19,1),(23,1)],26,7⟩),
  (1348584849,⟨[(3,2),(7,1),(11,1),(17,1)],7,5⟩),
  (35176010409,⟨[(3,1),(5,1),(29,1),(37,1),(41,1)],119,11⟩)]

private def initialBucket21Batch0_ok : PLift (initialBucket21Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket21 : List (ℕ × SeedKernel.Row) := initialBucket21Batch0

private def initialBucket21_ok : PLift (initialBucket21.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket21, initialBucket21Batch0_ok.down]

private def initialBucket22Batch0 : List (ℕ × SeedKernel.Row) := [
  (274843025,⟨[(3,1),(7,1),(11,1),(17,1)],68,10⟩),
  (543344285,⟨[(3,2),(11,1),(13,1),(29,1)],36,9⟩),
  (811681943,⟨[(3,2),(5,1),(17,1),(23,1)],12,6⟩),
  (811715493,⟨[(3,2),(7,1),(23,1),(37,1)],19,7⟩),
  (35175813807,⟨[(3,1),(5,1),(17,1),(37,1),(47,1)],96,10⟩)]

private def initialBucket22Batch0_ok : PLift (initialBucket22Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket22 : List (ℕ × SeedKernel.Row) := initialBucket22Batch0

private def initialBucket22_ok : PLift (initialBucket22.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket22, initialBucket22Batch0_ok.down]

private def initialBucket23Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809781,⟨[(3,1),(5,1),(7,1),(53,1)],71,11⟩),
  (274810269,⟨[(3,1),(5,1),(11,1),(29,1)],29,8⟩),
  (274810513,⟨[(3,1),(5,1),(13,1),(17,1)],28,8⟩),
  (543249065,⟨[(3,2),(5,1),(37,1),(41,1)],146,11⟩),
  (543345567,⟨[(3,2),(11,1),(23,1),(31,1)],119,11⟩),
  (811714213,⟨[(3,3),(7,1),(13,1),(37,1)],19,7⟩),
  (811813277,⟨[(3,3),(13,1),(19,1),(29,1)],35,8⟩),
  (1348584851,⟨[(3,2),(7,1),(11,1),(19,1)],7,7⟩)]

private def initialBucket23Batch0_ok : PLift (initialBucket23Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket23Batch1 : List (ℕ × SeedKernel.Row) := [
  (35176010411,⟨[(3,1),(5,1),(29,1),(37,1),(43,1)],124,11⟩),
  (35180005789,⟨[(3,1),(7,1),(17,1),(19,1),(29,1)],64,10⟩)]

private def initialBucket23Batch1_ok : PLift (initialBucket23Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket23 : List (ℕ × SeedKernel.Row) := initialBucket23Batch0 ++ initialBucket23Batch1

private def initialBucket23_ok : PLift (initialBucket23.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket23, List.all_append, initialBucket23Batch0_ok.down, initialBucket23Batch1_ok.down]

private def initialBucket24Batch0 : List (ℕ × SeedKernel.Row) := [
  (274843027,⟨[(3,1),(7,1),(11,1),(19,1)],50,10⟩),
  (543279261,⟨[(3,2),(7,1),(17,1),(29,1)],45,9⟩),
  (543344287,⟨[(3,2),(11,1),(13,1),(31,1)],39,10⟩),
  (543443351,⟨[(3,2),(17,1),(19,1),(23,1)],66,10⟩),
  (811814559,⟨[(3,3),(13,1),(29,1),(31,1)],25,7⟩),
  (1080149655,⟨[(3,2),(7,1),(13,1),(23,1)],19,7⟩),
  (1348651159,⟨[(3,3),(11,1),(17,1),(23,1)],26,7⟩),
  (1885521553,⟨[(3,2),(11,1),(13,1),(17,1)],36,8⟩)]

private def initialBucket24Batch0_ok : PLift (initialBucket24Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket24Batch1 : List (ℕ × SeedKernel.Row) := [
  (35179941801,⟨[(3,1),(7,1),(13,1),(31,1),(41,1)],37,9⟩),
  (35180007071,⟨[(3,1),(7,1),(17,1),(29,1),(31,1)],67,9⟩)]

private def initialBucket24Batch1_ok : PLift (initialBucket24Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket24 : List (ℕ × SeedKernel.Row) := initialBucket24Batch0 ++ initialBucket24Batch1

private def initialBucket24_ok : PLift (initialBucket24.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket24, List.all_append, initialBucket24Batch0_ok.down, initialBucket24Batch1_ok.down]

private def initialBucket25Batch0 : List (ℕ × SeedKernel.Row) := [
  (274810271,⟨[(3,1),(5,1),(11,1),(31,1)],78,10⟩),
  (274810515,⟨[(3,1),(5,1),(13,1),(19,1)],50,9⟩),
  (543246505,⟨[(3,2),(5,1),(17,1),(41,1)],44,9⟩),
  (543246749,⟨[(3,2),(5,1),(19,1),(29,1)],27,8⟩),
  (811779729,⟨[(3,2),(11,1),(13,1),(17,1)],36,8⟩),
  (811813279,⟨[(3,3),(13,1),(19,1),(31,1)],39,8⟩),
  (35175812773,⟨[(3,1),(5,1),(17,1),(29,1),(37,1)],80,10⟩),
  (35180005791,⟨[(3,1),(7,1),(17,1),(19,1),(31,1)],67,10⟩)]

private def initialBucket25Batch0_ok : PLift (initialBucket25Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket25 : List (ℕ × SeedKernel.Row) := initialBucket25Batch0

private def initialBucket25_ok : PLift (initialBucket25.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket25, initialBucket25Batch0_ok.down]

private def initialBucket26Batch0 : List (ℕ × SeedKernel.Row) := [
  (543248031,⟨[(3,2),(5,1),(29,1),(31,1)],72,10⟩),
  (543279263,⟨[(3,2),(7,1),(17,1),(31,1)],24,9⟩),
  (1080248477,⟨[(3,3),(13,1),(17,1),(29,1)],36,8⟩),
  (35175811493,⟨[(3,1),(5,1),(17,1),(19,1),(37,1)],51,9⟩),
  (35179941803,⟨[(3,1),(7,1),(13,1),(31,1),(43,1)],80,10⟩)]

private def initialBucket26Batch0_ok : PLift (initialBucket26Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket26 : List (ℕ × SeedKernel.Row) := initialBucket26Batch0

private def initialBucket26_ok : PLift (initialBucket26.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket26, initialBucket26Batch0_ok.down]

private def initialBucket27Batch0 : List (ℕ × SeedKernel.Row) := [
  (543246507,⟨[(3,2),(5,1),(17,1),(43,1)],40,8⟩),
  (543246751,⟨[(3,2),(5,1),(19,1),(31,1)],27,8⟩),
  (811779731,⟨[(3,3),(11,1),(13,1),(19,1)],19,7⟩),
  (1080215965,⟨[(3,2),(11,1),(19,1),(29,1)],36,8⟩),
  (1348584855,⟨[(3,2),(7,1),(11,1),(23,1)],7,7⟩),
  (35175846569,⟨[(3,1),(5,1),(19,1),(37,1),(41,1)],109,11⟩),
  (35188394391,⟨[(3,1),(11,1),(17,1),(19,1),(23,1)],50,11⟩)]

private def initialBucket27Batch0_ok : PLift (initialBucket27Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket27 : List (ℕ × SeedKernel.Row) := initialBucket27Batch0

private def initialBucket27_ok : PLift (initialBucket27.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket27, initialBucket27Batch0_ok.down]

private def initialBucket28Batch0 : List (ℕ × SeedKernel.Row) := [
  (274843031,⟨[(3,1),(7,1),(11,1),(23,1)],248,15⟩),
  (543245715,⟨[(3,2),(5,1),(11,1),(19,1)],8,7⟩),
  (811681949,⟨[(3,2),(5,1),(17,1),(29,1)],12,7⟩),
  (1885456531,⟨[(3,2),(7,1),(17,1),(19,1)],16,8⟩),
  (69560749727,⟨[(3,2),(17,1),(19,1),(29,1),(31,1)],26,7⟩)]

private def initialBucket28Batch0_ok : PLift (initialBucket28Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket28 : List (ℕ × SeedKernel.Row) := initialBucket28Batch0

private def initialBucket28_ok : PLift (initialBucket28.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket28, initialBucket28Batch0_ok.down]

private def initialBucket29Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809787,⟨[(3,1),(5,1),(7,1),(59,1)],74,11⟩),
  (274810519,⟨[(3,1),(5,1),(13,1),(23,1)],65,10⟩),
  (811714707,⟨[(3,2),(7,1),(17,1),(19,1)],16,8⟩),
  (1080150941,⟨[(3,2),(7,1),(23,1),(29,1)],19,9⟩),
  (35175812777,⟨[(3,1),(5,1),(17,1),(29,1),(41,1)],44,9⟩),
  (35175846571,⟨[(3,1),(5,1),(19,1),(37,1),(43,1)],94,10⟩)]

private def initialBucket29Batch0_ok : PLift (initialBucket29Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket29 : List (ℕ × SeedKernel.Row) := initialBucket29Batch0

private def initialBucket29_ok : PLift (initialBucket29.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket29, initialBucket29Batch0_ok.down]

private def initialBucket30Batch0 : List (ℕ × SeedKernel.Row) := [
  (543279511,⟨[(3,2),(7,1),(19,1),(23,1)],19,8⟩),
  (543344293,⟨[(3,2),(11,1),(13,1),(37,1)],118,10⟩),
  (811681951,⟨[(3,2),(5,1),(17,1),(31,1)],12,7⟩),
  (1080149661,⟨[(3,3),(7,1),(13,1),(29,1)],19,7⟩),
  (35175811497,⟨[(3,1),(5,1),(17,1),(19,1),(41,1)],54,9⟩),
  (35175845535,⟨[(3,1),(5,1),(19,1),(29,1),(31,1)],42,9⟩),
  (35180007077,⟨[(3,1),(7,1),(17,1),(29,1),(37,1)],104,10⟩)]

private def initialBucket30Batch0_ok : PLift (initialBucket30Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket30 : List (ℕ × SeedKernel.Row) := initialBucket30Batch0

private def initialBucket30_ok : PLift (initialBucket30.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket30, initialBucket30Batch0_ok.down]

private def initialBucket31Batch0 : List (ℕ × SeedKernel.Row) := [
  (274810277,⟨[(3,1),(5,1),(11,1),(37,1)],84,10⟩),
  (811779735,⟨[(3,3),(11,1),(13,1),(23,1)],30,8⟩),
  (1348683923,⟨[(3,3),(13,1),(17,1),(19,1)],39,8⟩),
  (35175812779,⟨[(3,1),(5,1),(17,1),(29,1),(43,1)],83,10⟩),
  (35180005797,⟨[(3,1),(7,1),(17,1),(19,1),(37,1)],54,10⟩)]

private def initialBucket31Batch0_ok : PLift (initialBucket31Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket31 : List (ℕ × SeedKernel.Row) := initialBucket31Batch0

private def initialBucket31_ok : PLift (initialBucket31.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket31, initialBucket31Batch0_ok.down]

private def initialBucket32Batch0 : List (ℕ × SeedKernel.Row) := [
  (543245719,⟨[(3,2),(5,1),(11,1),(23,1)],23,8⟩),
  (543248037,⟨[(3,2),(5,1),(29,1),(37,1)],119,11⟩),
  (543279269,⟨[(3,2),(7,1),(17,1),(37,1)],44,9⟩),
  (543378333,⟨[(3,2),(13,1),(23,1),(29,1)],207,12⟩),
  (1080149663,⟨[(3,3),(7,1),(13,1),(31,1)],19,7⟩),
  (1080248727,⟨[(3,3),(13,1),(19,1),(23,1)],39,9⟩),
  (35175811499,⟨[(3,1),(5,1),(17,1),(19,1),(43,1)],54,9⟩),
  (35176043177,⟨[(3,1),(5,1),(31,1),(37,1),(41,1)],123,11⟩)]

private def initialBucket32Batch0_ok : PLift (initialBucket32Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket32Batch1 : List (ℕ × SeedKernel.Row) := [
  (35192588695,⟨[(3,1),(13,1),(17,1),(19,1),(23,1)],49,11⟩)]

private def initialBucket32Batch1_ok : PLift (initialBucket32Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket32 : List (ℕ × SeedKernel.Row) := initialBucket32Batch0 ++ initialBucket32Batch1

private def initialBucket32_ok : PLift (initialBucket32.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket32, List.all_append, initialBucket32Batch0_ok.down, initialBucket32Batch1_ok.down]

private def initialBucket33Batch0 : List (ℕ × SeedKernel.Row) := [
  (543246757,⟨[(3,2),(5,1),(19,1),(37,1)],27,8⟩),
  (543278477,⟨[(3,2),(7,1),(11,1),(13,1)],7,5⟩),
  (811714711,⟨[(3,2),(7,1),(17,1),(23,1)],16,9⟩),
  (1080117395,⟨[(3,2),(5,1),(17,1),(19,1)],12,6⟩),
  (1348553629,⟨[(3,2),(5,1),(23,1),(29,1)],23,8⟩),
  (1348584861,⟨[(3,2),(7,1),(11,1),(29,1)],27,9⟩),
  (1348585105,⟨[(3,2),(7,1),(13,1),(17,1)],16,7⟩),
  (35188394397,⟨[(3,1),(11,1),(17,1),(19,1),(29,1)],43,9⟩)]

private def initialBucket33Batch0_ok : PLift (initialBucket33Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket33 : List (ℕ × SeedKernel.Row) := initialBucket33Batch0

private def initialBucket33_ok : PLift (initialBucket33.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket33, initialBucket33Batch0_ok.down]

private def initialBucket34Batch0 : List (ℕ × SeedKernel.Row) := [
  (274843281,⟨[(3,1),(7,1),(13,1),(17,1)],37,9⟩),
  (543344297,⟨[(3,2),(11,1),(13,1),(41,1)],80,10⟩),
  (811682199,⟨[(3,2),(5,1),(19,1),(23,1)],12,7⟩),
  (35176043179,⟨[(3,1),(5,1),(31,1),(37,1),(43,1)],124,11⟩)]

private def initialBucket34Batch0_ok : PLift (initialBucket34Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket34 : List (ℕ × SeedKernel.Row) := initialBucket34Batch0

private def initialBucket34_ok : PLift (initialBucket34.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket34, initialBucket34Batch0_ok.down]

private def initialBucket35Batch0 : List (ℕ × SeedKernel.Row) := [
  (274810281,⟨[(3,1),(5,1),(11,1),(41,1)],152,12⟩),
  (274810525,⟨[(3,1),(5,1),(13,1),(29,1)],65,10⟩),
  (1348585107,⟨[(3,1),(7,1),(13,1),(19,1)],19,7⟩),
  (1348683927,⟨[(3,3),(13,1),(17,1),(23,1)],39,8⟩),
  (1617086611,⟨[(3,2),(11,1),(17,1),(19,1)],36,9⟩),
  (35175812783,⟨[(3,1),(5,1),(17,1),(29,1),(47,1)],79,9⟩),
  (35180005801,⟨[(3,1),(7,1),(17,1),(19,1),(41,1)],57,10⟩),
  (35180039839,⟨[(3,1),(7,1),(19,1),(29,1),(31,1)],103,10⟩)]

private def initialBucket35Batch0_ok : PLift (initialBucket35Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket35Batch1 : List (ℕ × SeedKernel.Row) := [
  (35188329373,⟨[(3,1),(11,1),(13,1),(23,1),(29,1)],32,7⟩)]

private def initialBucket35Batch1_ok : PLift (initialBucket35Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket35 : List (ℕ × SeedKernel.Row) := initialBucket35Batch0 ++ initialBucket35Batch1

private def initialBucket35_ok : PLift (initialBucket35.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket35, List.all_append, initialBucket35Batch0_ok.down, initialBucket35Batch1_ok.down]

private def initialBucket36Batch0 : List (ℕ × SeedKernel.Row) := [
  (274843039,⟨[(3,1),(7,1),(11,1),(31,1)],248,15⟩),
  (274843283,⟨[(3,1),(7,1),(13,1),(19,1)],19,7⟩),
  (543248041,⟨[(3,2),(5,1),(29,1),(41,1)],82,11⟩),
  (543279273,⟨[(3,2),(7,1),(17,1),(41,1)],57,10⟩),
  (543279517,⟨[(3,2),(7,1),(19,1),(29,1)],19,9⟩),
  (543344787,⟨[(3,2),(11,1),(17,1),(19,1)],36,9⟩),
  (811681957,⟨[(3,3),(5,1),(17,1),(37,1)],12,6⟩),
  (811781021,⟨[(3,2),(11,1),(23,1),(29,1)],59,9⟩)]

private def initialBucket36Batch0_ok : PLift (initialBucket36Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket36Batch1 : List (ℕ × SeedKernel.Row) := [
  (1348651415,⟨[(3,3),(11,1),(19,1),(23,1)],26,7⟩),
  (1617020305,⟨[(3,2),(7,1),(11,1),(17,1)],7,5⟩),
  (35175717563,⟨[(3,1),(5,1),(11,1),(53,1),(59,1)],47,10⟩),
  (35175749039,⟨[(3,1),(5,1),(13,1),(43,1),(47,1)],42,8⟩),
  (35175811503,⟨[(3,1),(5,1),(17,1),(19,1),(47,1)],50,9⟩),
  (35175845541,⟨[(3,1),(5,1),(19,1),(29,1),(37,1)],84,10⟩)]

private def initialBucket36Batch1_ok : PLift (initialBucket36Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket36 : List (ℕ × SeedKernel.Row) := initialBucket36Batch0 ++ initialBucket36Batch1

private def initialBucket36_ok : PLift (initialBucket36.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket36, List.all_append, initialBucket36Batch0_ok.down, initialBucket36Batch1_ok.down]

private def initialBucket37Batch0 : List (ℕ × SeedKernel.Row) := [
  (274810283,⟨[(3,1),(5,1),(11,1),(43,1)],127,12⟩),
  (274810527,⟨[(3,1),(5,1),(13,1),(31,1)],135,12⟩),
  (543246761,⟨[(3,2),(5,1),(19,1),(41,1)],27,8⟩),
  (543278481,⟨[(3,2),(7,1),(11,1),(17,1)],7,5⟩),
  (543280799,⟨[(3,2),(7,1),(29,1),(31,1)],87,11⟩),
  (811779741,⟨[(3,2),(11,1),(13,1),(29,1)],36,9⟩),
  (1080117399,⟨[(3,2),(5,1),(17,1),(23,1)],12,6⟩),
  (35175813029,⟨[(3,1),(5,1),(17,1),(31,1),(37,1)],96,10⟩)]

private def initialBucket37Batch0_ok : PLift (initialBucket37Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket37Batch1 : List (ℕ × SeedKernel.Row) := [
  (35180005803,⟨[(3,1),(7,1),(17,1),(19,1),(43,1)],57,10⟩)]

private def initialBucket37Batch1_ok : PLift (initialBucket37Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket37 : List (ℕ × SeedKernel.Row) := initialBucket37Batch0 ++ initialBucket37Batch1

private def initialBucket37_ok : PLift (initialBucket37.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket37, List.all_append, initialBucket37Batch0_ok.down, initialBucket37Batch1_ok.down]

private def initialBucket38Batch0 : List (ℕ × SeedKernel.Row) := [
  (543245725,⟨[(3,2),(5,1),(11,1),(29,1)],23,8⟩),
  (543245969,⟨[(3,2),(5,1),(13,1),(17,1)],12,6⟩),
  (543279275,⟨[(3,2),(7,1),(17,1),(43,1)],87,10⟩),
  (543279519,⟨[(3,2),(7,1),(19,1),(31,1)],47,9⟩),
  (811781023,⟨[(3,3),(11,1),(23,1),(31,1)],50,9⟩),
  (1080248733,⟨[(3,3),(13,1),(19,1),(29,1)],35,8⟩),
  (1617020307,⟨[(3,2),(7,1),(11,1),(19,1)],7,7⟩)]

private def initialBucket38Batch0_ok : PLift (initialBucket38Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket38 : List (ℕ × SeedKernel.Row) := initialBucket38Batch0

private def initialBucket38_ok : PLift (initialBucket38.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket38, initialBucket38Batch0_ok.down]

private def initialBucket39Batch0 : List (ℕ × SeedKernel.Row) := [
  (543246763,⟨[(3,2),(5,1),(19,1),(43,1)],42,8⟩),
  (543278483,⟨[(3,2),(7,1),(11,1),(19,1)],7,7⟩),
  (811714717,⟨[(3,3),(7,1),(17,1),(29,1)],24,7⟩),
  (811779743,⟨[(3,3),(11,1),(13,1),(31,1)],30,7⟩),
  (811878807,⟨[(3,2),(17,1),(19,1),(23,1)],66,10⟩),
  (1348585111,⟨[(3,2),(7,1),(13,1),(23,1)],19,7⟩)]

private def initialBucket39Batch0_ok : PLift (initialBucket39Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket39 : List (ℕ × SeedKernel.Row) := initialBucket39Batch0

private def initialBucket39_ok : PLift (initialBucket39.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket39, initialBucket39Batch0_ok.down]

private def initialBucket40Batch0 : List (ℕ × SeedKernel.Row) := [
  (274843287,⟨[(3,1),(7,1),(13,1),(23,1)],250,15⟩),
  (543245727,⟨[(3,2),(5,1),(11,1),(31,1)],23,8⟩),
  (543245971,⟨[(3,2),(5,1),(13,1),(19,1)],12,6⟩),
  (543344791,⟨[(3,2),(11,1),(17,1),(23,1)],59,9⟩),
  (811681961,⟨[(3,3),(5,1),(17,1),(41,1)],12,6⟩),
  (811682205,⟨[(3,2),(5,1),(19,1),(29,1)],27,8⟩),
  (1080215185,⟨[(3,2),(11,1),(13,1),(17,1)],36,8⟩),
  (35175845545,⟨[(3,1),(5,1),(19,1),(29,1),(41,1)],56,9⟩)]

private def initialBucket40Batch0_ok : PLift (initialBucket40Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket40 : List (ℕ × SeedKernel.Row) := initialBucket40Batch0

private def initialBucket40_ok : PLift (initialBucket40.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket40, initialBucket40Batch0_ok.down]

private def initialBucket41Batch0 : List (ℕ × SeedKernel.Row) := [
  (811683487,⟨[(3,3),(5,1),(29,1),(31,1)],27,7⟩),
  (811714719,⟨[(3,2),(7,1),(17,1),(31,1)],24,9⟩),
  (35175813033,⟨[(3,1),(5,1),(17,1),(31,1),(41,1)],44,9⟩),
  (35180039845,⟨[(3,1),(7,1),(19,1),(29,1),(37,1)],104,11⟩)]

private def initialBucket41Batch0_ok : PLift (initialBucket41Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket41 : List (ℕ × SeedKernel.Row) := initialBucket41Batch0

private def initialBucket41_ok : PLift (initialBucket41.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket41, initialBucket41Batch0_ok.down]

private def initialBucket42Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809739,⟨[(3,1),(5,1),(7,1),(11,1)],3,4⟩),
  (274843045,⟨[(3,1),(7,1),(11,1),(37,1)],252,15⟩),
  (811682207,⟨[(3,2),(5,1),(19,1),(31,1)],27,8⟩),
  (1080215187,⟨[(3,3),(11,1),(13,1),(19,1)],19,7⟩),
  (1617020311,⟨[(3,2),(7,1),(11,1),(23,1)],7,7⟩),
  (35175749045,⟨[(3,1),(5,1),(13,1),(43,1),(53,1)],51,9⟩),
  (35175811509,⟨[(3,1),(5,1),(17,1),(19,1),(53,1)],65,9⟩),
  (35175814315,⟨[(3,1),(5,1),(17,1),(41,1),(43,1)],54,9⟩)]

private def initialBucket42Batch0_ok : PLift (initialBucket42Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket42Batch1 : List (ℕ × SeedKernel.Row) := [
  (35175845547,⟨[(3,1),(5,1),(19,1),(29,1),(43,1)],75,10⟩),
  (35176009637,⟨[(3,1),(5,1),(29,1),(31,1),(37,1)],105,10⟩),
  (35180007333,⟨[(3,1),(7,1),(17,1),(31,1),(37,1)],88,10⟩)]

private def initialBucket42Batch1_ok : PLift (initialBucket42Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket42 : List (ℕ × SeedKernel.Row) := initialBucket42Batch0 ++ initialBucket42Batch1

private def initialBucket42_ok : PLift (initialBucket42.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket42, List.all_append, initialBucket42Batch0_ok.down, initialBucket42Batch1_ok.down]

private def initialBucket43Batch0 : List (ℕ × SeedKernel.Row) := [
  (274810533,⟨[(3,1),(5,1),(13,1),(37,1)],65,10⟩),
  (543278487,⟨[(3,2),(7,1),(11,1),(23,1)],7,7⟩),
  (543280805,⟨[(3,2),(7,1),(29,1),(37,1)],90,11⟩),
  (1080117405,⟨[(3,2),(5,1),(17,1),(29,1)],12,7⟩),
  (35175813035,⟨[(3,1),(5,1),(17,1),(31,1),(43,1)],46,9⟩)]

private def initialBucket43Batch0_ok : PLift (initialBucket43Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket43 : List (ℕ × SeedKernel.Row) := initialBucket43Batch0

private def initialBucket43_ok : PLift (initialBucket43.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket43, initialBucket43Batch0_ok.down]

private def initialBucket44Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809741,⟨[(3,1),(5,1),(7,1),(13,1)],3,5⟩),
  (543245975,⟨[(3,2),(5,1),(13,1),(23,1)],12,6⟩),
  (543248293,⟨[(3,2),(5,1),(31,1),(37,1)],27,7⟩),
  (543279525,⟨[(3,2),(7,1),(19,1),(37,1)],56,10⟩),
  (1080150163,⟨[(3,2),(7,1),(17,1),(19,1)],16,8⟩)]

private def initialBucket44Batch0_ok : PLift (initialBucket44Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket44 : List (ℕ × SeedKernel.Row) := initialBucket44Batch0

private def initialBucket44_ok : PLift (initialBucket44.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket44, initialBucket44Batch0_ok.down]

private def initialBucket45Batch0 : List (ℕ × SeedKernel.Row) := [
  (811714967,⟨[(3,2),(7,1),(19,1),(23,1)],19,8⟩),
  (811779749,⟨[(3,3),(11,1),(13,1),(37,1)],36,8⟩),
  (811878813,⟨[(3,3),(17,1),(19,1),(29,1)],63,9⟩),
  (1080117407,⟨[(3,2),(5,1),(17,1),(31,1)],12,7⟩),
  (1348585117,⟨[(3,3),(7,1),(13,1),(29,1)],19,7⟩)]

private def initialBucket45Batch0_ok : PLift (initialBucket45Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket45 : List (ℕ × SeedKernel.Row) := initialBucket45Batch0

private def initialBucket45_ok : PLift (initialBucket45.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket45, initialBucket45Batch0_ok.down]

private def initialBucket46Batch0 : List (ℕ × SeedKernel.Row) := [
  (274843293,⟨[(3,1),(7,1),(13,1),(29,1)],206,15⟩),
  (543245733,⟨[(3,2),(5,1),(11,1),(37,1)],23,8⟩),
  (543344797,⟨[(3,2),(11,1),(17,1),(29,1)],36,9⟩),
  (1080215191,⟨[(3,3),(11,1),(13,1),(23,1)],30,8⟩),
  (1617119379,⟨[(3,3),(13,1),(17,1),(19,1)],39,8⟩),
  (35175814319,⟨[(3,1),(5,1),(17,1),(41,1),(47,1)],44,9⟩),
  (35175845551,⟨[(3,1),(5,1),(19,1),(29,1),(47,1)],84,9⟩),
  (35176009641,⟨[(3,1),(5,1),(29,1),(31,1),(41,1)],116,11⟩)]

private def initialBucket46Batch0_ok : PLift (initialBucket46Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket46 : List (ℕ × SeedKernel.Row) := initialBucket46Batch0

private def initialBucket46_ok : PLift (initialBucket46.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket46, initialBucket46Batch0_ok.down]

private def initialBucket47Batch0 : List (ℕ × SeedKernel.Row) := [
  (274810537,⟨[(3,1),(5,1),(13,1),(41,1)],93,12⟩),
  (543280809,⟨[(3,2),(7,1),(29,1),(41,1)],69,9⟩),
  (543377555,⟨[(3,2),(13,1),(17,1),(19,1)],48,10⟩),
  (811683493,⟨[(3,3),(5,1),(29,1),(37,1)],27,9⟩),
  (811714725,⟨[(3,3),(7,1),(17,1),(37,1)],24,7⟩),
  (811813789,⟨[(3,3),(13,1),(23,1),(29,1)],59,9⟩),
  (811878815,⟨[(3,3),(17,1),(19,1),(31,1)],66,10⟩),
  (1348684183,⟨[(3,3),(13,1),(19,1),(23,1)],39,9⟩)]

private def initialBucket47Batch0_ok : PLift (initialBucket47Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket47Batch1 : List (ℕ × SeedKernel.Row) := [
  (35175813039,⟨[(3,1),(5,1),(17,1),(31,1),(47,1)],62,10⟩),
  (35176010923,⟨[(3,1),(5,1),(29,1),(41,1),(43,1)],116,11⟩),
  (35180006301,⟨[(3,1),(7,1),(17,1),(23,1),(29,1)],67,9⟩)]

private def initialBucket47Batch1_ok : PLift (initialBucket47Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket47 : List (ℕ × SeedKernel.Row) := initialBucket47Batch0 ++ initialBucket47Batch1

private def initialBucket47_ok : PLift (initialBucket47.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket47, List.all_append, initialBucket47Batch0_ok.down, initialBucket47Batch1_ok.down]

private def initialBucket48Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809745,⟨[(3,1),(5,1),(7,1),(17,1)],15,7⟩),
  (543248297,⟨[(3,2),(5,1),(31,1),(41,1)],84,10⟩),
  (543279529,⟨[(3,2),(7,1),(19,1),(41,1)],56,10⟩),
  (543344799,⟨[(3,2),(11,1),(17,1),(31,1)],40,9⟩),
  (811682213,⟨[(3,2),(5,1),(19,1),(37,1)],27,8⟩),
  (811713933,⟨[(3,2),(7,1),(11,1),(13,1)],7,5⟩),
  (1080150167,⟨[(3,2),(7,1),(17,1),(23,1)],16,9⟩),
  (1617020561,⟨[(3,2),(7,1),(13,1),(17,1)],16,7⟩)]

private def initialBucket48Batch0_ok : PLift (initialBucket48Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket48Batch1 : List (ℕ × SeedKernel.Row) := [
  (35175811515,⟨[(3,1),(5,1),(17,1),(19,1),(59,1)],54,9⟩),
  (35175845797,⟨[(3,1),(5,1),(19,1),(31,1),(37,1)],68,9⟩),
  (35176009643,⟨[(3,1),(5,1),(29,1),(31,1),(43,1)],116,10⟩)]

private def initialBucket48Batch1_ok : PLift (initialBucket48Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket48 : List (ℕ × SeedKernel.Row) := initialBucket48Batch0 ++ initialBucket48Batch1

private def initialBucket48_ok : PLift (initialBucket48.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket48, List.all_append, initialBucket48Batch0_ok.down, initialBucket48Batch1_ok.down]

private def initialBucket49Batch0 : List (ℕ × SeedKernel.Row) := [
  (543247261,⟨[(3,2),(5,1),(23,1),(29,1)],23,8⟩),
  (543278493,⟨[(3,2),(7,1),(11,1),(29,1)],27,9⟩),
  (543278737,⟨[(3,2),(7,1),(13,1),(17,1)],16,7⟩),
  (811813791,⟨[(3,3),(13,1),(23,1),(31,1)],39,8⟩),
  (1080117655,⟨[(3,2),(5,1),(19,1),(23,1)],12,7⟩),
  (35175912105,⟨[(3,1),(5,1),(23,1),(37,1),(41,1)],104,10⟩),
  (35180006303,⟨[(3,1),(7,1),(17,1),(23,1),(31,1)],89,10⟩)]

private def initialBucket49Batch0_ok : PLift (initialBucket49Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket49 : List (ℕ × SeedKernel.Row) := initialBucket49Batch0

private def initialBucket49_ok : PLift (initialBucket49.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket49, initialBucket49Batch0_ok.down]

private def initialBucket50Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809747,⟨[(3,1),(5,1),(7,1),(19,1)],18,7⟩),
  (543245737,⟨[(3,2),(5,1),(11,1),(41,1)],23,8⟩),
  (543245981,⟨[(3,2),(5,1),(13,1),(29,1)],12,7⟩),
  (1617020563,⟨[(3,1),(7,1),(13,1),(19,1)],19,7⟩),
  (35175811517,⟨[(3,1),(5,1),(17,1),(19,1),(61,1)],54,9⟩),
  (35188328595,⟨[(3,1),(11,1),(13,1),(17,1),(19,1)],39,8⟩)]

private def initialBucket50Batch0_ok : PLift (initialBucket50Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket50 : List (ℕ × SeedKernel.Row) := initialBucket50Batch0

private def initialBucket50_ok : PLift (initialBucket50.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket50, initialBucket50Batch0_ok.down]

private def initialBucket51Batch0 : List (ℕ × SeedKernel.Row) := [
  (543247263,⟨[(3,2),(5,1),(23,1),(31,1)],23,8⟩),
  (543278495,⟨[(3,2),(7,1),(11,1),(31,1)],27,8⟩),
  (543278739,⟨[(3,1),(7,1),(13,1),(19,1)],19,7⟩),
  (543377559,⟨[(3,2),(13,1),(17,1),(23,1)],59,10⟩),
  (811714973,⟨[(3,2),(7,1),(19,1),(29,1)],19,9⟩),
  (811780243,⟨[(3,2),(11,1),(17,1),(19,1)],36,9⟩),
  (1080216477,⟨[(3,2),(11,1),(23,1),(29,1)],59,9⟩),
  (1885455761,⟨[(3,2),(7,1),(11,1),(17,1)],7,5⟩)]

private def initialBucket51Batch0_ok : PLift (initialBucket51Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket51Batch1 : List (ℕ × SeedKernel.Row) := [
  (35175912107,⟨[(3,1),(5,1),(23,1),(37,1),(43,1)],106,10⟩)]

private def initialBucket51Batch1_ok : PLift (initialBucket51Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket51 : List (ℕ × SeedKernel.Row) := initialBucket51Batch0 ++ initialBucket51Batch1

private def initialBucket51_ok : PLift (initialBucket51.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket51, List.all_append, initialBucket51Batch0_ok.down, initialBucket51Batch1_ok.down]

private def initialBucket52Batch0 : List (ℕ × SeedKernel.Row) := [
  (543245739,⟨[(3,2),(5,1),(11,1),(43,1)],23,8⟩),
  (543245983,⟨[(3,2),(5,1),(13,1),(31,1)],12,7⟩),
  (543345047,⟨[(3,2),(11,1),(19,1),(23,1)],75,10⟩),
  (811713937,⟨[(3,2),(7,1),(11,1),(17,1)],7,5⟩),
  (811716255,⟨[(3,3),(7,1),(29,1),(31,1)],27,7⟩),
  (1080215197,⟨[(3,2),(11,1),(13,1),(29,1)],36,9⟩),
  (1348552855,⟨[(3,2),(5,1),(17,1),(23,1)],12,6⟩),
  (35175845801,⟨[(3,1),(5,1),(19,1),(31,1),(41,1)],106,10⟩)]

private def initialBucket52Batch0_ok : PLift (initialBucket52Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket52Batch1 : List (ℕ × SeedKernel.Row) := [
  (35175911071,⟨[(3,1),(5,1),(23,1),(29,1),(31,1)],83,10⟩),
  (35179908767,⟨[(3,1),(7,1),(11,1),(29,1),(31,1)],28,7⟩)]

private def initialBucket52Batch1_ok : PLift (initialBucket52Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket52 : List (ℕ × SeedKernel.Row) := initialBucket52Batch0 ++ initialBucket52Batch1

private def initialBucket52_ok : PLift (initialBucket52.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket52, List.all_append, initialBucket52Batch0_ok.down, initialBucket52Batch1_ok.down]

private def initialBucket53Batch0 : List (ℕ × SeedKernel.Row) := [
  (274811031,⟨[(3,1),(5,1),(17,1),(23,1)],82,11⟩),
  (811714975,⟨[(3,3),(7,1),(19,1),(31,1)],46,9⟩),
  (1885455763,⟨[(3,2),(7,1),(11,1),(19,1)],7,7⟩),
  (35175844765,⟨[(3,1),(5,1),(19,1),(23,1),(29,1)],60,9⟩),
  (35175847083,⟨[(3,1),(5,1),(19,1),(41,1),(43,1)],75,10⟩),
  (35180040101,⟨[(3,1),(7,1),(19,1),(31,1),(37,1)],107,10⟩)]

private def initialBucket53Batch0_ok : PLift (initialBucket53Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket53 : List (ℕ × SeedKernel.Row) := initialBucket53Batch0

private def initialBucket53_ok : PLift (initialBucket53.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket53, initialBucket53Batch0_ok.down]

private def initialBucket54Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809751,⟨[(3,1),(5,1),(7,1),(23,1)],18,7⟩),
  (543344805,⟨[(3,2),(11,1),(17,1),(37,1)],87,10⟩),
  (811713939,⟨[(3,2),(7,1),(11,1),(19,1)],7,7⟩),
  (1080150173,⟨[(3,3),(7,1),(17,1),(29,1)],24,7⟩),
  (1080215199,⟨[(3,3),(11,1),(13,1),(31,1)],30,7⟩),
  (1080314263,⟨[(3,2),(17,1),(19,1),(23,1)],66,10⟩),
  (1617020567,⟨[(3,2),(7,1),(13,1),(23,1)],19,7⟩),
  (35175845803,⟨[(3,1),(5,1),(19,1),(31,1),(43,1)],88,10⟩)]

private def initialBucket54Batch0_ok : PLift (initialBucket54Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket54Batch1 : List (ℕ × SeedKernel.Row) := [
  (35188328599,⟨[(3,1),(11,1),(13,1),(17,1),(23,1)],23,7⟩)]

private def initialBucket54Batch1_ok : PLift (initialBucket54Batch1.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket54 : List (ℕ × SeedKernel.Row) := initialBucket54Batch0 ++ initialBucket54Batch1

private def initialBucket54_ok : PLift (initialBucket54.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket54, List.all_append, initialBucket54Batch0_ok.down, initialBucket54Batch1_ok.down]

private def initialBucket55Batch0 : List (ℕ × SeedKernel.Row) := [
  (543278743,⟨[(3,2),(7,1),(13,1),(23,1)],19,7⟩),
  (543281061,⟨[(3,2),(7,1),(31,1),(37,1)],87,11⟩),
  (811780247,⟨[(3,3),(11,1),(17,1),(23,1)],26,7⟩),
  (1080117661,⟨[(3,2),(5,1),(19,1),(29,1)],27,8⟩),
  (1348650641,⟨[(3,2),(11,1),(13,1),(17,1)],36,8⟩),
  (35175716789,⟨[(3,1),(5,1),(11,1),(47,1),(53,1)],47,10⟩),
  (35175844767,⟨[(3,1),(5,1),(19,1),(23,1),(31,1)],68,10⟩),
  (35180006309,⟨[(3,1),(7,1),(17,1),(23,1),(37,1)],126,11⟩)]

private def initialBucket55Batch0_ok : PLift (initialBucket55Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket55 : List (ℕ × SeedKernel.Row) := initialBucket55Batch0

private def initialBucket55_ok : PLift (initialBucket55.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket55, initialBucket55Batch0_ok.down]

private def initialBucket56Batch0 : List (ℕ × SeedKernel.Row) := [
  (543245743,⟨[(3,2),(5,1),(11,1),(47,1)],23,8⟩),
  (1080150175,⟨[(3,2),(7,1),(17,1),(31,1)],24,9⟩)]

private def initialBucket56Batch0_ok : PLift (initialBucket56Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket56 : List (ℕ × SeedKernel.Row) := initialBucket56Batch0

private def initialBucket56_ok : PLift (initialBucket56.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket56, initialBucket56Batch0_ok.down]

private def initialBucket57Batch0 : List (ℕ × SeedKernel.Row) := [
  (543247269,⟨[(3,2),(5,1),(23,1),(37,1)],35,8⟩),
  (543278501,⟨[(3,2),(7,1),(11,1),(37,1)],27,8⟩),
  (543377565,⟨[(3,2),(13,1),(17,1),(29,1)],76,10⟩),
  (1080117663,⟨[(3,2),(5,1),(19,1),(31,1)],27,8⟩),
  (1348650643,⟨[(3,3),(11,1),(13,1),(19,1)],19,7⟩),
  (35180105375,⟨[(3,1),(7,1),(23,1),(29,1),(31,1)],67,9⟩)]

private def initialBucket57Batch0_ok : PLift (initialBucket57Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket57 : List (ℕ × SeedKernel.Row) := initialBucket57Batch0

private def initialBucket57_ok : PLift (initialBucket57.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket57, initialBucket57Batch0_ok.down]

private def initialBucket58Batch0 : List (ℕ × SeedKernel.Row) := [
  (543245989,⟨[(3,2),(5,1),(13,1),(37,1)],36,8⟩),
  (543345053,⟨[(3,2),(11,1),(19,1),(29,1)],36,8⟩),
  (811713943,⟨[(3,2),(7,1),(11,1),(23,1)],7,7⟩),
  (1348552861,⟨[(3,2),(5,1),(17,1),(29,1)],12,7⟩),
  (35175845807,⟨[(3,1),(5,1),(19,1),(31,1),(47,1)],65,10⟩),
  (35175911077,⟨[(3,1),(5,1),(23,1),(29,1),(37,1)],124,10⟩),
  (35179908773,⟨[(3,1),(7,1),(11,1),(29,1),(37,1)],47,9⟩),
  (35180039069,⟨[(3,1),(7,1),(19,1),(23,1),(29,1)],39,8⟩)]

private def initialBucket58Batch0_ok : PLift (initialBucket58Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket58 : List (ℕ × SeedKernel.Row) := initialBucket58Batch0

private def initialBucket58_ok : PLift (initialBucket58.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket58, initialBucket58Batch0_ok.down]

private def initialBucket59Batch0 : List (ℕ × SeedKernel.Row) := [
  (543281065,⟨[(3,2),(7,1),(31,1),(41,1)],100,11⟩),
  (543346335,⟨[(3,2),(11,1),(29,1),(31,1)],209,12⟩),
  (543377567,⟨[(3,2),(13,1),(17,1),(31,1)],90,10⟩),
  (811681431,⟨[(3,2),(5,1),(13,1),(23,1)],12,6⟩),
  (811683749,⟨[(3,2),(5,1),(31,1),(37,1)],27,7⟩),
  (811714981,⟨[(3,3),(7,1),(19,1),(37,1)],43,9⟩),
  (1348585619,⟨[(3,2),(7,1),(17,1),(19,1)],16,8⟩),
  (35180006313,⟨[(3,1),(7,1),(17,1),(23,1),(41,1)],177,13⟩)]

private def initialBucket59Batch0_ok : PLift (initialBucket59Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket59 : List (ℕ × SeedKernel.Row) := initialBucket59Batch0

private def initialBucket59_ok : PLift (initialBucket59.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket59, initialBucket59Batch0_ok.down]

private def initialBucket60Batch0 : List (ℕ × SeedKernel.Row) := [
  (274809757,⟨[(3,1),(5,1),(7,1),(29,1)],18,9⟩),
  (543280029,⟨[(3,2),(7,1),(23,1),(29,1)],19,9⟩),
  (543345055,⟨[(3,2),(11,1),(19,1),(31,1)],83,10⟩),
  (1080150423,⟨[(3,2),(7,1),(19,1),(23,1)],19,8⟩),
  (1080314269,⟨[(3,3),(17,1),(19,1),(29,1)],63,9⟩),
  (35179942569,⟨[(3,1),(7,1),(13,1),(37,1),(41,1)],37,9⟩),
  (35180039071,⟨[(3,1),(7,1),(19,1),(23,1),(31,1)],38,9⟩),
  (35188328605,⟨[(3,1),(11,1),(13,1),(17,1),(29,1)],39,8⟩)]

private def initialBucket60Batch0_ok : PLift (initialBucket60Batch0.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by decide +kernel

private def initialBucket60 : List (ℕ × SeedKernel.Row) := initialBucket60Batch0

private def initialBucket60_ok : PLift (initialBucket60.all (fun row => SeedKernel.rowOK row.2) = true) := PLift.up <| by simp [initialBucket60, initialBucket60Batch0_ok.down]


private def selectedInitialRows : ℕ → List (ℕ × SeedKernel.Row)
  | 0 => initialBucket0
  | 1 => initialBucket1
  | 2 => initialBucket2
  | 3 => initialBucket3
  | 4 => initialBucket4
  | 5 => initialBucket5
  | 6 => initialBucket6
  | 7 => initialBucket7
  | 8 => initialBucket8
  | 9 => initialBucket9
  | 10 => initialBucket10
  | 11 => initialBucket11
  | 12 => initialBucket12
  | 13 => initialBucket13
  | 14 => initialBucket14
  | 15 => initialBucket15
  | 16 => initialBucket16
  | 17 => initialBucket17
  | 18 => initialBucket18
  | 19 => initialBucket19
  | 20 => initialBucket20
  | 21 => initialBucket21
  | 22 => initialBucket22
  | 23 => initialBucket23
  | 24 => initialBucket24
  | 25 => initialBucket25
  | 26 => initialBucket26
  | 27 => initialBucket27
  | 28 => initialBucket28
  | 29 => initialBucket29
  | 30 => initialBucket30
  | 31 => initialBucket31
  | 32 => initialBucket32
  | 33 => initialBucket33
  | 34 => initialBucket34
  | 35 => initialBucket35
  | 36 => initialBucket36
  | 37 => initialBucket37
  | 38 => initialBucket38
  | 39 => initialBucket39
  | 40 => initialBucket40
  | 41 => initialBucket41
  | 42 => initialBucket42
  | 43 => initialBucket43
  | 44 => initialBucket44
  | 45 => initialBucket45
  | 46 => initialBucket46
  | 47 => initialBucket47
  | 48 => initialBucket48
  | 49 => initialBucket49
  | 50 => initialBucket50
  | 51 => initialBucket51
  | 52 => initialBucket52
  | 53 => initialBucket53
  | 54 => initialBucket54
  | 55 => initialBucket55
  | 56 => initialBucket56
  | 57 => initialBucket57
  | 58 => initialBucket58
  | 59 => initialBucket59
  | 60 => initialBucket60
  | _ => []

private lemma selectedInitialRows_ok (i : ℕ) :
    (selectedInitialRows i).all (fun row => SeedKernel.rowOK row.2) = true := by
  unfold selectedInitialRows
  split
  · exact initialBucket0_ok.down
  · exact initialBucket1_ok.down
  · exact initialBucket2_ok.down
  · exact initialBucket3_ok.down
  · exact initialBucket4_ok.down
  · exact initialBucket5_ok.down
  · exact initialBucket6_ok.down
  · exact initialBucket7_ok.down
  · exact initialBucket8_ok.down
  · exact initialBucket9_ok.down
  · exact initialBucket10_ok.down
  · exact initialBucket11_ok.down
  · exact initialBucket12_ok.down
  · exact initialBucket13_ok.down
  · exact initialBucket14_ok.down
  · exact initialBucket15_ok.down
  · exact initialBucket16_ok.down
  · exact initialBucket17_ok.down
  · exact initialBucket18_ok.down
  · exact initialBucket19_ok.down
  · exact initialBucket20_ok.down
  · exact initialBucket21_ok.down
  · exact initialBucket22_ok.down
  · exact initialBucket23_ok.down
  · exact initialBucket24_ok.down
  · exact initialBucket25_ok.down
  · exact initialBucket26_ok.down
  · exact initialBucket27_ok.down
  · exact initialBucket28_ok.down
  · exact initialBucket29_ok.down
  · exact initialBucket30_ok.down
  · exact initialBucket31_ok.down
  · exact initialBucket32_ok.down
  · exact initialBucket33_ok.down
  · exact initialBucket34_ok.down
  · exact initialBucket35_ok.down
  · exact initialBucket36_ok.down
  · exact initialBucket37_ok.down
  · exact initialBucket38_ok.down
  · exact initialBucket39_ok.down
  · exact initialBucket40_ok.down
  · exact initialBucket41_ok.down
  · exact initialBucket42_ok.down
  · exact initialBucket43_ok.down
  · exact initialBucket44_ok.down
  · exact initialBucket45_ok.down
  · exact initialBucket46_ok.down
  · exact initialBucket47_ok.down
  · exact initialBucket48_ok.down
  · exact initialBucket49_ok.down
  · exact initialBucket50_ok.down
  · exact initialBucket51_ok.down
  · exact initialBucket52_ok.down
  · exact initialBucket53_ok.down
  · exact initialBucket54_ok.down
  · exact initialBucket55_ok.down
  · exact initialBucket56_ok.down
  · exact initialBucket57_ok.down
  · exact initialBucket58_ok.down
  · exact initialBucket59_ok.down
  · exact initialBucket60_ok.down
  · rfl


private def selectedRepairRowsBatch0 : List RepairSeed := [
  ⟨[(3,1),(5,1),(11,1),(31,1),(53,1)],29,8⟩,
  ⟨[(3,1),(5,1),(11,1),(31,1),(59,1)],29,9⟩,
  ⟨[(3,1),(5,1),(11,1),(31,1),(61,1)],29,9⟩,
  ⟨[(3,1),(5,1),(11,1),(37,1),(59,1)],29,9⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(43,1)],41,8⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(47,1)],44,9⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(53,1)],44,9⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(59,1)],44,8⟩]

private lemma selectedRepairRowsBatch0_ok : selectedRepairRowsBatch0.all (RepairSeed.ok) = true := by decide +kernel

private def selectedRepairRowsBatch1 : List RepairSeed := [
  ⟨[(3,1),(5,1),(11,1),(43,1),(47,1)],41,8⟩,
  ⟨[(3,1),(5,1),(11,1),(43,1),(53,1)],41,8⟩,
  ⟨[(3,1),(5,1),(13,1),(19,1),(59,1)],70,9⟩,
  ⟨[(3,1),(5,1),(13,1),(19,1),(61,1)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(19,1),(67,1)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(23,1),(59,1)],51,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(37,1)],31,7⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(37,2)],31,7⟩]

private lemma selectedRepairRowsBatch1_ok : selectedRepairRowsBatch1.all (RepairSeed.ok) = true := by decide +kernel

private def selectedRepairRowsBatch2 : List RepairSeed := [
  ⟨[(3,1),(5,1),(13,1),(31,1),(41,1)],39,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(43,1)],42,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(47,1)],78,10⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(53,1)],42,9⟩,
  ⟨[(3,1),(7,1),(11,1),(17,1),(43,1)],31,8⟩,
  ⟨[(3,1),(7,1),(11,1),(17,1),(47,1)],31,10⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(29,1)],83,10⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(29,2)],83,10⟩]

private lemma selectedRepairRowsBatch2_ok : selectedRepairRowsBatch2.all (RepairSeed.ok) = true := by decide +kernel

private def selectedRepairRowsBatch3 : List RepairSeed := [
  ⟨[(3,1),(7,1),(11,1),(23,1),(31,1)],21,7⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(31,2)],21,7⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(37,1)],87,11⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(37,2)],87,11⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(41,1)],51,9⟩,
  ⟨[(3,1),(7,1),(11,1),(31,1),(37,1)],31,7⟩,
  ⟨[(3,1),(7,1),(11,1),(31,1),(37,2)],31,7⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(29,1)],20,6⟩]

private lemma selectedRepairRowsBatch3_ok : selectedRepairRowsBatch3.all (RepairSeed.ok) = true := by decide +kernel

private def selectedRepairRowsBatch4 : List RepairSeed := [
  ⟨[(3,1),(7,1),(13,1),(23,1),(29,2)],20,6⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(31,1)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(31,2)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(37,1)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(37,2)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(29,1),(31,1)],28,7⟩,
  ⟨[(3,1),(7,1),(13,1),(29,1),(31,2)],28,7⟩,
  ⟨[(3,1),(7,1),(13,1),(29,1),(37,1)],28,8⟩]

private lemma selectedRepairRowsBatch4_ok : selectedRepairRowsBatch4.all (RepairSeed.ok) = true := by decide +kernel

private def selectedRepairRowsBatch5 : List RepairSeed := [
  ⟨[(3,1),(7,1),(13,1),(29,1),(37,2)],28,8⟩]

private lemma selectedRepairRowsBatch5_ok : selectedRepairRowsBatch5.all (RepairSeed.ok) = true := by decide +kernel

private def selectedRepairRows : List RepairSeed := selectedRepairRowsBatch0 ++ selectedRepairRowsBatch1 ++ selectedRepairRowsBatch2 ++ selectedRepairRowsBatch3 ++ selectedRepairRowsBatch4 ++ selectedRepairRowsBatch5

private def selectedRepairRows_ok : PLift (selectedRepairRows.all (RepairSeed.ok) = true) := PLift.up <| by simp [selectedRepairRows, List.all_append, selectedRepairRowsBatch0_ok, selectedRepairRowsBatch1_ok, selectedRepairRowsBatch2_ok, selectedRepairRowsBatch3_ok, selectedRepairRowsBatch4_ok, selectedRepairRowsBatch5_ok]


private def selectedInitialKey (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map Prod.fst).foldl (fun k p => 128*k+p) (fs.headD (0,0)).2

def initialSeed? (fs : List (ℕ × ℕ)) : Option ℕ :=
  ((selectedInitialRows (selectedInitialKey fs % 61)).find?
    (fun row => row.1 == selectedInitialKey fs)).bind
    (fun row => SeedKernel.applyRow? row.2 fs)

lemma initialSeed?_sound : SeedLookupSound initialSeed? := by
  intro fs L h
  unfold initialSeed? at h
  cases found : (selectedInitialRows (selectedInitialKey fs % 61)).find?
      (fun row => row.1 == selectedInitialKey fs) with
  | none => simp [found] at h
  | some row =>
    have mem := List.mem_of_find?_eq_some found
    have ok := List.all_eq_true.mp (selectedInitialRows_ok _) row mem
    exact SeedKernel.applyRow_sound ok (by simpa [found] using h)

def lookupRepair (fs : List (ℕ × ℕ)) : Option ℕ :=
  (selectedRepairRows.find? (fun c => c.factors == fs)).map RepairSeed.lower

lemma lookupRepair_sound : SeedLookupSound lookupRepair := by
  intro fs L h
  unfold lookupRepair at h
  cases found : selectedRepairRows.find? (fun c => c.factors == fs) with
  | none => simp [found] at h
  | some row =>
    have mem := List.mem_of_find?_eq_some found
    have factor_eq : row.factors = fs :=
      beq_iff_eq.mp (List.find?_some (p := fun c : RepairSeed => c.factors == fs) found)
    have ok := List.all_eq_true.mp selectedRepairRows_ok.down row mem
    have lower_eq : row.lower = L := by simpa [found] using h
    simpa only [factor_eq, lower_eq] using row.sound ok

end

end OMA.WeirdThirteen

namespace OMA.WeirdThirteen
open OMA.WeirdSeven OMA.WeirdSeven.H3

-- Seventeen new five-factor subset-sum certificates cover the remaining branches.
def extraRepairSeeds : List RepairSeed := [
  ⟨[(3,1), (5,1), (11,1), (37,1), (61,1)], 84, 10⟩,
  ⟨[(3,1), (5,1), (11,1), (41,1), (61,1)], 44, 8⟩,
  ⟨[(3,1), (5,1), (11,1), (43,1), (59,1)], 41, 9⟩,
  ⟨[(3,1), (5,1), (11,1), (43,1), (61,1)], 84, 10⟩,
  ⟨[(3,1), (5,1), (13,1), (23,1), (61,1)], 51, 9⟩,
  ⟨[(3,1), (5,1), (13,1), (23,1), (67,1)], 65, 9⟩,
  ⟨[(3,1), (5,1), (13,1), (31,1), (59,1)], 42, 9⟩,
  ⟨[(3,1), (5,1), (17,1), (23,1), (53,1)], 66, 10⟩,
  ⟨[(3,1), (7,1), (11,1), (17,1), (53,1)], 31, 9⟩,
  ⟨[(3,1), (7,1), (11,1), (23,1), (43,1)], 50, 9⟩,
  ⟨[(3,1), (7,1), (11,1), (31,1), (41,1)], 31, 7⟩,
  ⟨[(3,1), (7,1), (11,1), (37,1), (41,1)], 105, 11⟩,
  ⟨[(3,1), (7,1), (13,1), (23,1), (41,1)], 20, 7⟩,
  ⟨[(3,1), (7,2), (19,1), (23,1), (41,1)], 40, 9⟩,
  ⟨[(3,1), (11,2), (17,1), (23,1), (29,1)], 43, 8⟩,
  ⟨[(3,1), (11,3), (17,1), (23,1), (29,1)], 43, 8⟩,
  ⟨[(3,2), (17,1), (23,1), (29,1), (31,1)], 77, 10⟩,
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def extraRepairSeeds_ok : PLift (extraRepairSeeds.all RepairSeed.ok = true) := PLift.up <| by decide +kernel

def lookupExtra (fs : List (ℕ × ℕ)) : Option ℕ :=
  (extraRepairSeeds.find? (fun c => c.factors == fs)).map RepairSeed.lower

lemma lookupExtra_sound {fs : List (ℕ × ℕ)} {L : ℕ} (h : lookupExtra fs = some L) :
    GrowCover (factValue fs) L := by
  unfold lookupExtra at h
  cases he : extraRepairSeeds.find? (fun c => c.factors == fs) with
  | none => simp [he] at h
  | some c =>
    have hm := List.mem_of_find?_eq_some he
    have hb : (c.factors == fs) = true := List.find?_some (p := fun a : RepairSeed => a.factors == fs) he
    have hf : c.factors = fs := beq_iff_eq.mp hb
    simp only [he, Option.map_some, Option.some.injEq] at h
    simpa only [hf, h] using c.sound (List.all_eq_true.mp extraRepairSeeds_ok.down c hm)

def fallbackLookup (first second : SeedLookup) : SeedLookup := fun fs =>
  match first fs with
  | some n => some n
  | none => second fs

lemma fallbackLookup_sound {first second : SeedLookup}
    (hfirst : SeedLookupSound first) (hsecond : SeedLookupSound second) :
    SeedLookupSound (fallbackLookup first second) := by
  intro fs L h
  unfold fallbackLookup at h
  cases hf : first fs with
  | none => exact hsecond (by simpa [hf] using h)
  | some n => exact hfirst (by simpa [hf] using h)

abbrev initialSeedExtra : SeedLookup := fallbackLookup initialSeed? lookupExtra
abbrev repairExtra : SeedLookup := fallbackLookup lookupRepair lookupExtra

lemma initialSeedExtra_sound : SeedLookupSound initialSeedExtra :=
  fallbackLookup_sound (fun h => initialSeed?_sound h) (fun h => lookupExtra_sound h)

lemma repairExtra_sound : SeedLookupSound repairExtra :=
  fallbackLookup_sound (fun h => lookupRepair_sound h) (fun h => lookupExtra_sound h)
end OMA.WeirdThirteen

namespace OMA.WeirdThirteen.KernelRootPrimitive
open OMA.WeirdSeven OMA.WeirdSeven.H3
private abbrev S : StopTest13 := fullParity13 prefixBits
private abbrev A : SeedLookup := initialSeedExtra
private abbrev R : SeedLookup := repairExtra
private abbrev accepts := nodeTest13 S A R 1300
private abbrev children (r : ℕ) (n : KernelNode13) := (childNodes13 A R 1300 r n).getD []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
section

private def n3 : KernelNode13 := ⟨[(3,1)],3,4,0,primeAtlas.drop 0⟩
private abbrev c3 := children 10 n3
private def n15 : KernelNode13 := ⟨[(3,1),(5,1)],15,24,0,primeAtlas.drop 1⟩
private abbrev c15 := children 9 n15
private def n105 : KernelNode13 := ⟨[(3,1),(5,1),(7,1)],105,192,0,primeAtlas.drop 2⟩
private abbrev c105 := children 8 n105
private def batch105_0 : PLift (childSlice13 (accepts 9) c105 0 12) := PLift.up <| by decide +kernel
private def batch105_12 : PLift (childSlice13 (accepts 9) c105 12 12) := PLift.up <| by decide +kernel
private def batch105_24 : PLift (childSlice13 (accepts 9) c105 24 3) := PLift.up <| by decide +kernel
private def closed105 : PLift (accepts 10 n105 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch105_0.down
  apply suffixOfSlice13 batch105_12.down
  apply suffixOfSlice13 batch105_24.down
  exact suffixEnd13 (i := 27) (by decide +kernel)

private def n735 : KernelNode13 := ⟨[(3,1),(5,1),(7,2)],735,1368,0,primeAtlas.drop 2⟩
private abbrev c735 := children 8 n735
private def batch735_0 : PLift (childSlice13 (accepts 9) c735 0 12) := PLift.up <| by decide +kernel
private def batch735_12 : PLift (childSlice13 (accepts 9) c735 12 2) := PLift.up <| by decide +kernel
private def closed735 : PLift (accepts 10 n735 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch735_0.down
  apply suffixOfSlice13 batch735_12.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def n165 : KernelNode13 := ⟨[(3,1),(5,1),(11,1)],165,288,0,primeAtlas.drop 3⟩
private abbrev c165 := children 8 n165
private def batch165_0 : PLift (childSlice13 (accepts 9) c165 0 12) := PLift.up <| by decide +kernel
private def batch165_12 : PLift (childSlice13 (accepts 9) c165 12 4) := PLift.up <| by decide +kernel
private def batch165_16 : PLift (childSlice13 (accepts 9) c165 16 2) := PLift.up <| by decide +kernel
private def batch165_18 : PLift (childSlice13 (accepts 9) c165 18 2) := PLift.up <| by decide +kernel
private def batch165_20 : PLift (childSlice13 (accepts 9) c165 20 2) := PLift.up <| by decide +kernel
private def closed165 : PLift (accepts 10 n165 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch165_0.down
  apply suffixOfSlice13 batch165_12.down
  apply suffixOfSlice13 batch165_16.down
  apply suffixOfSlice13 batch165_18.down
  apply suffixOfSlice13 batch165_20.down
  exact suffixEnd13 (i := 22) (by decide +kernel)

private def n1815 : KernelNode13 := ⟨[(3,1),(5,1),(11,2)],1815,3192,0,primeAtlas.drop 3⟩
private abbrev c1815 := children 8 n1815
private def batch1815_0 : PLift (childSlice13 (accepts 9) c1815 0 12) := PLift.up <| by decide +kernel
private def batch1815_12 : PLift (childSlice13 (accepts 9) c1815 12 2) := PLift.up <| by decide +kernel
private def closed1815 : PLift (accepts 10 n1815 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch1815_0.down
  apply suffixOfSlice13 batch1815_12.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def n195 : KernelNode13 := ⟨[(3,1),(5,1),(13,1)],195,336,0,primeAtlas.drop 4⟩
private abbrev c195 := children 8 n195
private def n3705 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(19,1)],3705,6720,50,primeAtlas.drop 6⟩
private abbrev c3705 := children 7 n3705
private def batch3705_0 : PLift (childSlice13 (accepts 8) c3705 0 12) := PLift.up <| by decide +kernel
private def batch3705_12 : PLift (childSlice13 (accepts 8) c3705 12 5) := PLift.up <| by decide +kernel
private def closed3705 : PLift (accepts 9 n3705 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch3705_0.down
  apply suffixOfSlice13 batch3705_12.down
  exact suffixEnd13 (i := 17) (by decide +kernel)

private def n4485 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(23,1)],4485,8064,65,primeAtlas.drop 7⟩
private abbrev c4485 := children 7 n4485
private def batch4485_0 : PLift (childSlice13 (accepts 8) c4485 0 7) := PLift.up <| by decide +kernel
private def batch4485_7 : PLift (childSlice13 (accepts 8) c4485 7 1) := PLift.up <| by decide +kernel
private def batch4485_8 : PLift (childSlice13 (accepts 8) c4485 8 1) := PLift.up <| by decide +kernel
private def batch4485_9 : PLift (childSlice13 (accepts 8) c4485 9 1) := PLift.up <| by decide +kernel
private def batch4485_10 : PLift (childSlice13 (accepts 8) c4485 10 1) := PLift.up <| by decide +kernel
private def batch4485_11 : PLift (childSlice13 (accepts 8) c4485 11 2) := PLift.up <| by decide +kernel
private def closed4485 : PLift (accepts 9 n4485 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch4485_0.down
  apply suffixOfSlice13 batch4485_7.down
  apply suffixOfSlice13 batch4485_8.down
  apply suffixOfSlice13 batch4485_9.down
  apply suffixOfSlice13 batch4485_10.down
  apply suffixOfSlice13 batch4485_11.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def n6045 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1)],6045,10752,135,primeAtlas.drop 9⟩
private abbrev c6045 := children 7 n6045
private def n223665 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(37,1)],223665,408576,31,primeAtlas.drop 10⟩
private abbrev c223665 := children 6 n223665
private def n11854245 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(37,1),(53,1)],11854245,22063104,31,primeAtlas.drop 14⟩
private abbrev c11854245 := children 5 n11854245
private def batch11854245_0 : PLift (childSlice13 (accepts 6) c11854245 0 4) := PLift.up <| by decide +kernel
private def batch11854245_4 : PLift (childSlice13 (accepts 6) c11854245 4 2) := PLift.up <| by decide +kernel
private def closed11854245 : PLift (accepts 7 n11854245 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch11854245_0.down
  apply suffixOfSlice13 batch11854245_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch223665_0 : PLift (childSlice13 (accepts 7) c223665 0 1) := PLift.up <| by decide +kernel
private def batch223665_1 : PLift (childSlice13 (accepts 7) c223665 1 2) := PLift.up <| by decide +kernel
private def batch223665_3 : PLift (childSlice13 (accepts 7) c223665 3 1) := PLift.up <| by decide +kernel
private def batch223665_4 : PLift (childSlice13 (accepts 7) c223665 4 1) := PLift.up <| sliceOne13 (x := n11854245) (by decide +kernel) closed11854245.down
private def batch223665_5 : PLift (childSlice13 (accepts 7) c223665 5 1) := PLift.up <| by decide +kernel
private def batch223665_6 : PLift (childSlice13 (accepts 7) c223665 6 3) := PLift.up <| by decide +kernel
private def closed223665 : PLift (accepts 8 n223665 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch223665_0.down
  apply suffixOfSlice13 batch223665_1.down
  apply suffixOfSlice13 batch223665_3.down
  apply suffixOfSlice13 batch223665_4.down
  apply suffixOfSlice13 batch223665_5.down
  apply suffixOfSlice13 batch223665_6.down
  exact suffixEnd13 (i := 9) (by decide +kernel)

private def n247845 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(41,1)],247845,451584,39,primeAtlas.drop 11⟩
private abbrev c247845 := children 6 n247845
private def n11648715 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(41,1),(47,1)],11648715,21676032,39,primeAtlas.drop 13⟩
private abbrev c11648715 := children 5 n11648715
private def batch11648715_0 : PLift (childSlice13 (accepts 6) c11648715 0 4) := PLift.up <| by decide +kernel
private def batch11648715_4 : PLift (childSlice13 (accepts 6) c11648715 4 3) := PLift.up <| by decide +kernel
private def closed11648715 : PLift (accepts 7 n11648715 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch11648715_0.down
  apply suffixOfSlice13 batch11648715_4.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n13135785 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(41,1),(53,1)],13135785,24385536,39,primeAtlas.drop 14⟩
private abbrev c13135785 := children 5 n13135785
private def batch13135785_0 : PLift (childSlice13 (accepts 6) c13135785 0 2) := PLift.up <| by decide +kernel
private def batch13135785_2 : PLift (childSlice13 (accepts 6) c13135785 2 4) := PLift.up <| by decide +kernel
private def closed13135785 : PLift (accepts 7 n13135785 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch13135785_0.down
  apply suffixOfSlice13 batch13135785_2.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch247845_0 : PLift (childSlice13 (accepts 7) c247845 0 1) := PLift.up <| by decide +kernel
private def batch247845_1 : PLift (childSlice13 (accepts 7) c247845 1 1) := PLift.up <| sliceOne13 (x := n11648715) (by decide +kernel) closed11648715.down
private def batch247845_2 : PLift (childSlice13 (accepts 7) c247845 2 1) := PLift.up <| sliceOne13 (x := n13135785) (by decide +kernel) closed13135785.down
private def batch247845_3 : PLift (childSlice13 (accepts 7) c247845 3 1) := PLift.up <| by decide +kernel
private def batch247845_4 : PLift (childSlice13 (accepts 7) c247845 4 3) := PLift.up <| by decide +kernel
private def closed247845 : PLift (accepts 8 n247845 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch247845_0.down
  apply suffixOfSlice13 batch247845_1.down
  apply suffixOfSlice13 batch247845_2.down
  apply suffixOfSlice13 batch247845_3.down
  apply suffixOfSlice13 batch247845_4.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n259935 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(43,1)],259935,473088,42,primeAtlas.drop 12⟩
private abbrev c259935 := children 6 n259935
private def n12216945 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(43,1),(47,1)],12216945,22708224,42,primeAtlas.drop 13⟩
private abbrev c12216945 := children 5 n12216945
private def batch12216945_0 : PLift (childSlice13 (accepts 6) c12216945 0 3) := PLift.up <| by decide +kernel
private def batch12216945_3 : PLift (childSlice13 (accepts 6) c12216945 3 4) := PLift.up <| by decide +kernel
private def closed12216945 : PLift (accepts 7 n12216945 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch12216945_0.down
  apply suffixOfSlice13 batch12216945_3.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n13776555 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(43,1),(53,1)],13776555,25546752,42,primeAtlas.drop 14⟩
private abbrev c13776555 := children 5 n13776555
private def batch13776555_0 : PLift (childSlice13 (accepts 6) c13776555 0 2) := PLift.up <| by decide +kernel
private def batch13776555_2 : PLift (childSlice13 (accepts 6) c13776555 2 3) := PLift.up <| by decide +kernel
private def batch13776555_5 : PLift (childSlice13 (accepts 6) c13776555 5 1) := PLift.up <| by decide +kernel
private def closed13776555 : PLift (accepts 7 n13776555 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch13776555_0.down
  apply suffixOfSlice13 batch13776555_2.down
  apply suffixOfSlice13 batch13776555_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch259935_0 : PLift (childSlice13 (accepts 7) c259935 0 1) := PLift.up <| sliceOne13 (x := n12216945) (by decide +kernel) closed12216945.down
private def batch259935_1 : PLift (childSlice13 (accepts 7) c259935 1 1) := PLift.up <| sliceOne13 (x := n13776555) (by decide +kernel) closed13776555.down
private def batch259935_2 : PLift (childSlice13 (accepts 7) c259935 2 1) := PLift.up <| by decide +kernel
private def batch259935_3 : PLift (childSlice13 (accepts 7) c259935 3 2) := PLift.up <| by decide +kernel
private def closed259935 : PLift (accepts 8 n259935 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch259935_0.down
  apply suffixOfSlice13 batch259935_1.down
  apply suffixOfSlice13 batch259935_2.down
  apply suffixOfSlice13 batch259935_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n284115 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(47,1)],284115,516096,78,primeAtlas.drop 13⟩
private abbrev c284115 := children 6 n284115
private def n15058095 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(31,1),(47,1),(53,1)],15058095,27869184,78,primeAtlas.drop 14⟩
private abbrev c15058095 := children 5 n15058095
private def batch15058095_0 : PLift (childSlice13 (accepts 6) c15058095 0 2) := PLift.up <| by decide +kernel
private def batch15058095_2 : PLift (childSlice13 (accepts 6) c15058095 2 3) := PLift.up <| by decide +kernel
private def closed15058095 : PLift (accepts 7 n15058095 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch15058095_0.down
  apply suffixOfSlice13 batch15058095_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch284115_0 : PLift (childSlice13 (accepts 7) c284115 0 1) := PLift.up <| sliceOne13 (x := n15058095) (by decide +kernel) closed15058095.down
private def batch284115_1 : PLift (childSlice13 (accepts 7) c284115 1 2) := PLift.up <| by decide +kernel
private def batch284115_3 : PLift (childSlice13 (accepts 7) c284115 3 1) := PLift.up <| by decide +kernel
private def closed284115 : PLift (accepts 8 n284115 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch284115_0.down
  apply suffixOfSlice13 batch284115_1.down
  apply suffixOfSlice13 batch284115_3.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch6045_0 : PLift (childSlice13 (accepts 8) c6045 0 1) := PLift.up <| sliceOne13 (x := n223665) (by decide +kernel) closed223665.down
private def batch6045_1 : PLift (childSlice13 (accepts 8) c6045 1 1) := PLift.up <| by decide +kernel
private def batch6045_2 : PLift (childSlice13 (accepts 8) c6045 2 1) := PLift.up <| sliceOne13 (x := n247845) (by decide +kernel) closed247845.down
private def batch6045_3 : PLift (childSlice13 (accepts 8) c6045 3 1) := PLift.up <| sliceOne13 (x := n259935) (by decide +kernel) closed259935.down
private def batch6045_4 : PLift (childSlice13 (accepts 8) c6045 4 1) := PLift.up <| sliceOne13 (x := n284115) (by decide +kernel) closed284115.down
private def batch6045_5 : PLift (childSlice13 (accepts 8) c6045 5 1) := PLift.up <| by decide +kernel
private def batch6045_6 : PLift (childSlice13 (accepts 8) c6045 6 1) := PLift.up <| by decide +kernel
private def closed6045 : PLift (accepts 9 n6045 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch6045_0.down
  apply suffixOfSlice13 batch6045_1.down
  apply suffixOfSlice13 batch6045_2.down
  apply suffixOfSlice13 batch6045_3.down
  apply suffixOfSlice13 batch6045_4.down
  apply suffixOfSlice13 batch6045_5.down
  apply suffixOfSlice13 batch6045_6.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n7215 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(37,1)],7215,12768,65,primeAtlas.drop 10⟩
private abbrev c7215 := children 7 n7215
private def n295815 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(37,1),(41,1)],295815,536256,65,primeAtlas.drop 11⟩
private abbrev c295815 := children 6 n295815
private def n12720045 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(37,1),(41,1),(43,1)],12720045,23595264,65,primeAtlas.drop 12⟩
private abbrev c12720045 := children 5 n12720045
private def batch12720045_0 : PLift (childSlice13 (accepts 6) c12720045 0 2) := PLift.up <| by decide +kernel
private def batch12720045_2 : PLift (childSlice13 (accepts 6) c12720045 2 1) := PLift.up <| by decide +kernel
private def batch12720045_3 : PLift (childSlice13 (accepts 6) c12720045 3 2) := PLift.up <| by decide +kernel
private def batch12720045_5 : PLift (childSlice13 (accepts 6) c12720045 5 3) := PLift.up <| by decide +kernel
private def closed12720045 : PLift (accepts 7 n12720045 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch12720045_0.down
  apply suffixOfSlice13 batch12720045_2.down
  apply suffixOfSlice13 batch12720045_3.down
  apply suffixOfSlice13 batch12720045_5.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n13903305 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(37,1),(41,1),(47,1)],13903305,25740288,65,primeAtlas.drop 13⟩
private abbrev c13903305 := children 5 n13903305
private def batch13903305_0 : PLift (childSlice13 (accepts 6) c13903305 0 1) := PLift.up <| by decide +kernel
private def batch13903305_1 : PLift (childSlice13 (accepts 6) c13903305 1 1) := PLift.up <| by decide +kernel
private def batch13903305_2 : PLift (childSlice13 (accepts 6) c13903305 2 2) := PLift.up <| by decide +kernel
private def batch13903305_4 : PLift (childSlice13 (accepts 6) c13903305 4 2) := PLift.up <| by decide +kernel
private def closed13903305 : PLift (accepts 7 n13903305 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch13903305_0.down
  apply suffixOfSlice13 batch13903305_1.down
  apply suffixOfSlice13 batch13903305_2.down
  apply suffixOfSlice13 batch13903305_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n15678195 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(37,1),(41,1),(53,1)],15678195,28957824,65,primeAtlas.drop 14⟩
private abbrev c15678195 := children 5 n15678195
private def batch15678195_0 : PLift (childSlice13 (accepts 6) c15678195 0 2) := PLift.up <| by decide +kernel
private def batch15678195_2 : PLift (childSlice13 (accepts 6) c15678195 2 3) := PLift.up <| by decide +kernel
private def closed15678195 : PLift (accepts 7 n15678195 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch15678195_0.down
  apply suffixOfSlice13 batch15678195_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch295815_0 : PLift (childSlice13 (accepts 7) c295815 0 1) := PLift.up <| sliceOne13 (x := n12720045) (by decide +kernel) closed12720045.down
private def batch295815_1 : PLift (childSlice13 (accepts 7) c295815 1 1) := PLift.up <| sliceOne13 (x := n13903305) (by decide +kernel) closed13903305.down
private def batch295815_2 : PLift (childSlice13 (accepts 7) c295815 2 1) := PLift.up <| sliceOne13 (x := n15678195) (by decide +kernel) closed15678195.down
private def batch295815_3 : PLift (childSlice13 (accepts 7) c295815 3 1) := PLift.up <| by decide +kernel
private def batch295815_4 : PLift (childSlice13 (accepts 7) c295815 4 2) := PLift.up <| by decide +kernel
private def closed295815 : PLift (accepts 8 n295815 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch295815_0.down
  apply suffixOfSlice13 batch295815_1.down
  apply suffixOfSlice13 batch295815_2.down
  apply suffixOfSlice13 batch295815_3.down
  apply suffixOfSlice13 batch295815_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n310245 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(37,1),(43,1)],310245,561792,65,primeAtlas.drop 12⟩
private abbrev c310245 := children 6 n310245
private def n14581515 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(37,1),(43,1),(47,1)],14581515,26966016,65,primeAtlas.drop 13⟩
private abbrev c14581515 := children 5 n14581515
private def batch14581515_0 : PLift (childSlice13 (accepts 6) c14581515 0 1) := PLift.up <| by decide +kernel
private def batch14581515_1 : PLift (childSlice13 (accepts 6) c14581515 1 1) := PLift.up <| by decide +kernel
private def batch14581515_2 : PLift (childSlice13 (accepts 6) c14581515 2 2) := PLift.up <| by decide +kernel
private def batch14581515_4 : PLift (childSlice13 (accepts 6) c14581515 4 2) := PLift.up <| by decide +kernel
private def closed14581515 : PLift (accepts 7 n14581515 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch14581515_0.down
  apply suffixOfSlice13 batch14581515_1.down
  apply suffixOfSlice13 batch14581515_2.down
  apply suffixOfSlice13 batch14581515_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n16442985 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(37,1),(43,1),(53,1)],16442985,30336768,65,primeAtlas.drop 14⟩
private abbrev c16442985 := children 5 n16442985
private def batch16442985_0 : PLift (childSlice13 (accepts 6) c16442985 0 2) := PLift.up <| by decide +kernel
private def batch16442985_2 : PLift (childSlice13 (accepts 6) c16442985 2 2) := PLift.up <| by decide +kernel
private def closed16442985 : PLift (accepts 7 n16442985 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch16442985_0.down
  apply suffixOfSlice13 batch16442985_2.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch310245_0 : PLift (childSlice13 (accepts 7) c310245 0 1) := PLift.up <| sliceOne13 (x := n14581515) (by decide +kernel) closed14581515.down
private def batch310245_1 : PLift (childSlice13 (accepts 7) c310245 1 1) := PLift.up <| sliceOne13 (x := n16442985) (by decide +kernel) closed16442985.down
private def batch310245_2 : PLift (childSlice13 (accepts 7) c310245 2 1) := PLift.up <| by decide +kernel
private def batch310245_3 : PLift (childSlice13 (accepts 7) c310245 3 2) := PLift.up <| by decide +kernel
private def closed310245 : PLift (accepts 8 n310245 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch310245_0.down
  apply suffixOfSlice13 batch310245_1.down
  apply suffixOfSlice13 batch310245_2.down
  apply suffixOfSlice13 batch310245_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n339105 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(37,1),(47,1)],339105,612864,65,primeAtlas.drop 13⟩
private abbrev c339105 := children 6 n339105
private def batch339105_0 : PLift (childSlice13 (accepts 7) c339105 0 1) := PLift.up <| by decide +kernel
private def batch339105_1 : PLift (childSlice13 (accepts 7) c339105 1 2) := PLift.up <| by decide +kernel
private def closed339105 : PLift (accepts 8 n339105 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch339105_0.down
  apply suffixOfSlice13 batch339105_1.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch7215_0 : PLift (childSlice13 (accepts 8) c7215 0 1) := PLift.up <| sliceOne13 (x := n295815) (by decide +kernel) closed295815.down
private def batch7215_1 : PLift (childSlice13 (accepts 8) c7215 1 1) := PLift.up <| sliceOne13 (x := n310245) (by decide +kernel) closed310245.down
private def batch7215_2 : PLift (childSlice13 (accepts 8) c7215 2 1) := PLift.up <| sliceOne13 (x := n339105) (by decide +kernel) closed339105.down
private def batch7215_3 : PLift (childSlice13 (accepts 8) c7215 3 1) := PLift.up <| by decide +kernel
private def batch7215_4 : PLift (childSlice13 (accepts 8) c7215 4 1) := PLift.up <| by decide +kernel
private def closed7215 : PLift (accepts 9 n7215 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch7215_0.down
  apply suffixOfSlice13 batch7215_1.down
  apply suffixOfSlice13 batch7215_2.down
  apply suffixOfSlice13 batch7215_3.down
  apply suffixOfSlice13 batch7215_4.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n7995 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(41,1)],7995,14112,93,primeAtlas.drop 11⟩
private abbrev c7995 := children 7 n7995
private def n343785 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(41,1),(43,1)],343785,620928,93,primeAtlas.drop 12⟩
private abbrev c343785 := children 6 n343785
private def n16157895 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(41,1),(43,1),(47,1)],16157895,29804544,93,primeAtlas.drop 13⟩
private abbrev c16157895 := children 5 n16157895
private def batch16157895_0 : PLift (childSlice13 (accepts 6) c16157895 0 1) := PLift.up <| by decide +kernel
private def batch16157895_1 : PLift (childSlice13 (accepts 6) c16157895 1 2) := PLift.up <| by decide +kernel
private def batch16157895_3 : PLift (childSlice13 (accepts 6) c16157895 3 2) := PLift.up <| by decide +kernel
private def closed16157895 : PLift (accepts 7 n16157895 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch16157895_0.down
  apply suffixOfSlice13 batch16157895_1.down
  apply suffixOfSlice13 batch16157895_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch343785_0 : PLift (childSlice13 (accepts 7) c343785 0 1) := PLift.up <| sliceOne13 (x := n16157895) (by decide +kernel) closed16157895.down
private def batch343785_1 : PLift (childSlice13 (accepts 7) c343785 1 1) := PLift.up <| by decide +kernel
private def batch343785_2 : PLift (childSlice13 (accepts 7) c343785 2 2) := PLift.up <| by decide +kernel
private def closed343785 : PLift (accepts 8 n343785 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch343785_0.down
  apply suffixOfSlice13 batch343785_1.down
  apply suffixOfSlice13 batch343785_2.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch7995_0 : PLift (childSlice13 (accepts 8) c7995 0 1) := PLift.up <| sliceOne13 (x := n343785) (by decide +kernel) closed343785.down
private def batch7995_1 : PLift (childSlice13 (accepts 8) c7995 1 1) := PLift.up <| by decide +kernel
private def batch7995_2 : PLift (childSlice13 (accepts 8) c7995 2 1) := PLift.up <| by decide +kernel
private def closed7995 : PLift (accepts 9 n7995 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch7995_0.down
  apply suffixOfSlice13 batch7995_1.down
  apply suffixOfSlice13 batch7995_2.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def n8385 : KernelNode13 := ⟨[(3,1),(5,1),(13,1),(43,1)],8385,14784,0,primeAtlas.drop 12⟩
private abbrev c8385 := children 7 n8385
private def batch8385_0 : PLift (childSlice13 (accepts 8) c8385 0 1) := PLift.up <| by decide +kernel
private def batch8385_1 : PLift (childSlice13 (accepts 8) c8385 1 1) := PLift.up <| by decide +kernel
private def closed8385 : PLift (accepts 9 n8385 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch8385_0.down
  apply suffixOfSlice13 batch8385_1.down
  exact suffixEnd13 (i := 2) (by decide +kernel)

private def batch195_0 : PLift (childSlice13 (accepts 9) c195 0 3) := PLift.up <| by decide +kernel
private def batch195_3 : PLift (childSlice13 (accepts 9) c195 3 1) := PLift.up <| sliceOne13 (x := n3705) (by decide +kernel) closed3705.down
private def batch195_4 : PLift (childSlice13 (accepts 9) c195 4 2) := PLift.up <| by decide +kernel
private def batch195_6 : PLift (childSlice13 (accepts 9) c195 6 1) := PLift.up <| sliceOne13 (x := n4485) (by decide +kernel) closed4485.down
private def batch195_7 : PLift (childSlice13 (accepts 9) c195 7 2) := PLift.up <| by decide +kernel
private def batch195_9 : PLift (childSlice13 (accepts 9) c195 9 1) := PLift.up <| by decide +kernel
private def batch195_10 : PLift (childSlice13 (accepts 9) c195 10 1) := PLift.up <| sliceOne13 (x := n6045) (by decide +kernel) closed6045.down
private def batch195_11 : PLift (childSlice13 (accepts 9) c195 11 1) := PLift.up <| by decide +kernel
private def batch195_12 : PLift (childSlice13 (accepts 9) c195 12 1) := PLift.up <| sliceOne13 (x := n7215) (by decide +kernel) closed7215.down
private def batch195_13 : PLift (childSlice13 (accepts 9) c195 13 1) := PLift.up <| sliceOne13 (x := n7995) (by decide +kernel) closed7995.down
private def batch195_14 : PLift (childSlice13 (accepts 9) c195 14 1) := PLift.up <| sliceOne13 (x := n8385) (by decide +kernel) closed8385.down
private def batch195_15 : PLift (childSlice13 (accepts 9) c195 15 1) := PLift.up <| by decide +kernel
private def closed195 : PLift (accepts 10 n195 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch195_0.down
  apply suffixOfSlice13 batch195_3.down
  apply suffixOfSlice13 batch195_4.down
  apply suffixOfSlice13 batch195_6.down
  apply suffixOfSlice13 batch195_7.down
  apply suffixOfSlice13 batch195_9.down
  apply suffixOfSlice13 batch195_10.down
  apply suffixOfSlice13 batch195_11.down
  apply suffixOfSlice13 batch195_12.down
  apply suffixOfSlice13 batch195_13.down
  apply suffixOfSlice13 batch195_14.down
  apply suffixOfSlice13 batch195_15.down
  exact suffixEnd13 (i := 16) (by decide +kernel)

private def n255 : KernelNode13 := ⟨[(3,1),(5,1),(17,1)],255,432,0,primeAtlas.drop 5⟩
private abbrev c255 := children 8 n255
private def n4845 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1)],4845,8640,0,primeAtlas.drop 6⟩
private abbrev c4845 := children 7 n4845
private def n150195 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(31,1)],150195,276480,31,primeAtlas.drop 9⟩
private abbrev c150195 := children 6 n150195
private def batch150195_0 : PLift (childSlice13 (accepts 7) c150195 0 11) := PLift.up <| by decide +kernel
private def batch150195_11 : PLift (childSlice13 (accepts 7) c150195 11 2) := PLift.up <| by decide +kernel
private def closed150195 : PLift (accepts 8 n150195 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch150195_0.down
  apply suffixOfSlice13 batch150195_11.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def n198645 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(41,1)],198645,362880,54,primeAtlas.drop 11⟩
private abbrev c198645 := children 6 n198645
private def n8541735 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(41,1),(43,1)],8541735,15966720,54,primeAtlas.drop 12⟩
private abbrev c8541735 := children 5 n8541735
private def batch8541735_0 : PLift (childSlice13 (accepts 6) c8541735 0 7) := PLift.up <| by decide +kernel
private def batch8541735_7 : PLift (childSlice13 (accepts 6) c8541735 7 2) := PLift.up <| by decide +kernel
private def closed8541735 : PLift (accepts 7 n8541735 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch8541735_0.down
  apply suffixOfSlice13 batch8541735_7.down
  exact suffixEnd13 (i := 9) (by decide +kernel)

private def n9336315 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(41,1),(47,1)],9336315,17418240,54,primeAtlas.drop 13⟩
private abbrev c9336315 := children 5 n9336315
private def batch9336315_0 : PLift (childSlice13 (accepts 6) c9336315 0 2) := PLift.up <| by decide +kernel
private def batch9336315_2 : PLift (childSlice13 (accepts 6) c9336315 2 2) := PLift.up <| by decide +kernel
private def batch9336315_4 : PLift (childSlice13 (accepts 6) c9336315 4 2) := PLift.up <| by decide +kernel
private def batch9336315_6 : PLift (childSlice13 (accepts 6) c9336315 6 2) := PLift.up <| by decide +kernel
private def closed9336315 : PLift (accepts 7 n9336315 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch9336315_0.down
  apply suffixOfSlice13 batch9336315_2.down
  apply suffixOfSlice13 batch9336315_4.down
  apply suffixOfSlice13 batch9336315_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n10528185 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(41,1),(53,1)],10528185,19595520,54,primeAtlas.drop 14⟩
private abbrev c10528185 := children 5 n10528185
private def batch10528185_0 : PLift (childSlice13 (accepts 6) c10528185 0 1) := PLift.up <| by decide +kernel
private def batch10528185_1 : PLift (childSlice13 (accepts 6) c10528185 1 2) := PLift.up <| by decide +kernel
private def batch10528185_3 : PLift (childSlice13 (accepts 6) c10528185 3 3) := PLift.up <| by decide +kernel
private def batch10528185_6 : PLift (childSlice13 (accepts 6) c10528185 6 1) := PLift.up <| by decide +kernel
private def closed10528185 : PLift (accepts 7 n10528185 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch10528185_0.down
  apply suffixOfSlice13 batch10528185_1.down
  apply suffixOfSlice13 batch10528185_3.down
  apply suffixOfSlice13 batch10528185_6.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n11720055 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(41,1),(59,1)],11720055,21772800,54,primeAtlas.drop 15⟩
private abbrev c11720055 := children 5 n11720055
private def batch11720055_0 : PLift (childSlice13 (accepts 6) c11720055 0 2) := PLift.up <| by decide +kernel
private def batch11720055_2 : PLift (childSlice13 (accepts 6) c11720055 2 3) := PLift.up <| by decide +kernel
private def closed11720055 : PLift (accepts 7 n11720055 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch11720055_0.down
  apply suffixOfSlice13 batch11720055_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch198645_0 : PLift (childSlice13 (accepts 7) c198645 0 1) := PLift.up <| sliceOne13 (x := n8541735) (by decide +kernel) closed8541735.down
private def batch198645_1 : PLift (childSlice13 (accepts 7) c198645 1 1) := PLift.up <| sliceOne13 (x := n9336315) (by decide +kernel) closed9336315.down
private def batch198645_2 : PLift (childSlice13 (accepts 7) c198645 2 1) := PLift.up <| sliceOne13 (x := n10528185) (by decide +kernel) closed10528185.down
private def batch198645_3 : PLift (childSlice13 (accepts 7) c198645 3 1) := PLift.up <| sliceOne13 (x := n11720055) (by decide +kernel) closed11720055.down
private def batch198645_4 : PLift (childSlice13 (accepts 7) c198645 4 2) := PLift.up <| by decide +kernel
private def batch198645_6 : PLift (childSlice13 (accepts 7) c198645 6 1) := PLift.up <| by decide +kernel
private def closed198645 : PLift (accepts 8 n198645 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch198645_0.down
  apply suffixOfSlice13 batch198645_1.down
  apply suffixOfSlice13 batch198645_2.down
  apply suffixOfSlice13 batch198645_3.down
  apply suffixOfSlice13 batch198645_4.down
  apply suffixOfSlice13 batch198645_6.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n208335 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(43,1)],208335,380160,54,primeAtlas.drop 12⟩
private abbrev c208335 := children 6 n208335
private def n9791745 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(43,1),(47,1)],9791745,18247680,54,primeAtlas.drop 13⟩
private abbrev c9791745 := children 5 n9791745
private def batch9791745_0 : PLift (childSlice13 (accepts 6) c9791745 0 2) := PLift.up <| by decide +kernel
private def batch9791745_2 : PLift (childSlice13 (accepts 6) c9791745 2 2) := PLift.up <| by decide +kernel
private def batch9791745_4 : PLift (childSlice13 (accepts 6) c9791745 4 2) := PLift.up <| by decide +kernel
private def batch9791745_6 : PLift (childSlice13 (accepts 6) c9791745 6 2) := PLift.up <| by decide +kernel
private def closed9791745 : PLift (accepts 7 n9791745 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch9791745_0.down
  apply suffixOfSlice13 batch9791745_2.down
  apply suffixOfSlice13 batch9791745_4.down
  apply suffixOfSlice13 batch9791745_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n11041755 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(43,1),(53,1)],11041755,20528640,54,primeAtlas.drop 14⟩
private abbrev c11041755 := children 5 n11041755
private def batch11041755_0 : PLift (childSlice13 (accepts 6) c11041755 0 1) := PLift.up <| by decide +kernel
private def batch11041755_1 : PLift (childSlice13 (accepts 6) c11041755 1 2) := PLift.up <| by decide +kernel
private def batch11041755_3 : PLift (childSlice13 (accepts 6) c11041755 3 3) := PLift.up <| by decide +kernel
private def closed11041755 : PLift (accepts 7 n11041755 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch11041755_0.down
  apply suffixOfSlice13 batch11041755_1.down
  apply suffixOfSlice13 batch11041755_3.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n12291765 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(43,1),(59,1)],12291765,22809600,54,primeAtlas.drop 15⟩
private abbrev c12291765 := children 5 n12291765
private def batch12291765_0 : PLift (childSlice13 (accepts 6) c12291765 0 3) := PLift.up <| by decide +kernel
private def batch12291765_3 : PLift (childSlice13 (accepts 6) c12291765 3 2) := PLift.up <| by decide +kernel
private def closed12291765 : PLift (accepts 7 n12291765 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch12291765_0.down
  apply suffixOfSlice13 batch12291765_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch208335_0 : PLift (childSlice13 (accepts 7) c208335 0 1) := PLift.up <| sliceOne13 (x := n9791745) (by decide +kernel) closed9791745.down
private def batch208335_1 : PLift (childSlice13 (accepts 7) c208335 1 1) := PLift.up <| sliceOne13 (x := n11041755) (by decide +kernel) closed11041755.down
private def batch208335_2 : PLift (childSlice13 (accepts 7) c208335 2 1) := PLift.up <| sliceOne13 (x := n12291765) (by decide +kernel) closed12291765.down
private def batch208335_3 : PLift (childSlice13 (accepts 7) c208335 3 2) := PLift.up <| by decide +kernel
private def batch208335_5 : PLift (childSlice13 (accepts 7) c208335 5 1) := PLift.up <| by decide +kernel
private def closed208335 : PLift (accepts 8 n208335 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch208335_0.down
  apply suffixOfSlice13 batch208335_1.down
  apply suffixOfSlice13 batch208335_2.down
  apply suffixOfSlice13 batch208335_3.down
  apply suffixOfSlice13 batch208335_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n227715 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(47,1)],227715,414720,50,primeAtlas.drop 13⟩
private abbrev c227715 := children 6 n227715
private def n12068895 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(47,1),(53,1)],12068895,22394880,50,primeAtlas.drop 14⟩
private abbrev c12068895 := children 5 n12068895
private def batch12068895_0 : PLift (childSlice13 (accepts 6) c12068895 0 1) := PLift.up <| by decide +kernel
private def batch12068895_1 : PLift (childSlice13 (accepts 6) c12068895 1 3) := PLift.up <| by decide +kernel
private def batch12068895_4 : PLift (childSlice13 (accepts 6) c12068895 4 2) := PLift.up <| by decide +kernel
private def closed12068895 : PLift (accepts 7 n12068895 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch12068895_0.down
  apply suffixOfSlice13 batch12068895_1.down
  apply suffixOfSlice13 batch12068895_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch227715_0 : PLift (childSlice13 (accepts 7) c227715 0 1) := PLift.up <| sliceOne13 (x := n12068895) (by decide +kernel) closed12068895.down
private def batch227715_1 : PLift (childSlice13 (accepts 7) c227715 1 1) := PLift.up <| by decide +kernel
private def batch227715_2 : PLift (childSlice13 (accepts 7) c227715 2 3) := PLift.up <| by decide +kernel
private def closed227715 : PLift (accepts 8 n227715 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch227715_0.down
  apply suffixOfSlice13 batch227715_1.down
  apply suffixOfSlice13 batch227715_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n256785 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(19,1),(53,1)],256785,466560,65,primeAtlas.drop 14⟩
private abbrev c256785 := children 6 n256785
private def batch256785_0 : PLift (childSlice13 (accepts 7) c256785 0 1) := PLift.up <| by decide +kernel
private def batch256785_1 : PLift (childSlice13 (accepts 7) c256785 1 2) := PLift.up <| by decide +kernel
private def closed256785 : PLift (accepts 8 n256785 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch256785_0.down
  apply suffixOfSlice13 batch256785_1.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch4845_0 : PLift (childSlice13 (accepts 8) c4845 0 5) := PLift.up <| by decide +kernel
private def batch4845_5 : PLift (childSlice13 (accepts 8) c4845 5 1) := PLift.up <| sliceOne13 (x := n150195) (by decide +kernel) closed150195.down
private def batch4845_6 : PLift (childSlice13 (accepts 8) c4845 6 3) := PLift.up <| by decide +kernel
private def batch4845_9 : PLift (childSlice13 (accepts 8) c4845 9 1) := PLift.up <| sliceOne13 (x := n198645) (by decide +kernel) closed198645.down
private def batch4845_10 : PLift (childSlice13 (accepts 8) c4845 10 1) := PLift.up <| sliceOne13 (x := n208335) (by decide +kernel) closed208335.down
private def batch4845_11 : PLift (childSlice13 (accepts 8) c4845 11 1) := PLift.up <| sliceOne13 (x := n227715) (by decide +kernel) closed227715.down
private def batch4845_12 : PLift (childSlice13 (accepts 8) c4845 12 1) := PLift.up <| sliceOne13 (x := n256785) (by decide +kernel) closed256785.down
private def batch4845_13 : PLift (childSlice13 (accepts 8) c4845 13 2) := PLift.up <| by decide +kernel
private def closed4845 : PLift (accepts 9 n4845 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch4845_0.down
  apply suffixOfSlice13 batch4845_5.down
  apply suffixOfSlice13 batch4845_6.down
  apply suffixOfSlice13 batch4845_9.down
  apply suffixOfSlice13 batch4845_10.down
  apply suffixOfSlice13 batch4845_11.down
  apply suffixOfSlice13 batch4845_12.down
  apply suffixOfSlice13 batch4845_13.down
  exact suffixEnd13 (i := 15) (by decide +kernel)

private def n5865 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1)],5865,10368,82,primeAtlas.drop 7⟩
private abbrev c5865 := children 7 n5865
private def n181815 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(31,1)],181815,331776,82,primeAtlas.drop 9⟩
private abbrev c181815 := children 6 n181815
private def n6727155 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(31,1),(37,1)],6727155,12607488,82,primeAtlas.drop 10⟩
private abbrev c6727155 := children 5 n6727155
private def batch6727155_0 : PLift (childSlice13 (accepts 6) c6727155 0 12) := PLift.up <| by decide +kernel
private def batch6727155_12 : PLift (childSlice13 (accepts 6) c6727155 12 3) := PLift.up <| by decide +kernel
private def closed6727155 : PLift (accepts 7 n6727155 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch6727155_0.down
  apply suffixOfSlice13 batch6727155_12.down
  exact suffixEnd13 (i := 15) (by decide +kernel)

private def n7454415 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(31,1),(41,1)],7454415,13934592,82,primeAtlas.drop 11⟩
private abbrev c7454415 := children 5 n7454415
private def batch7454415_0 : PLift (childSlice13 (accepts 6) c7454415 0 7) := PLift.up <| by decide +kernel
private def batch7454415_7 : PLift (childSlice13 (accepts 6) c7454415 7 1) := PLift.up <| by decide +kernel
private def batch7454415_8 : PLift (childSlice13 (accepts 6) c7454415 8 2) := PLift.up <| by decide +kernel
private def batch7454415_10 : PLift (childSlice13 (accepts 6) c7454415 10 2) := PLift.up <| by decide +kernel
private def closed7454415 : PLift (accepts 7 n7454415 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch7454415_0.down
  apply suffixOfSlice13 batch7454415_7.down
  apply suffixOfSlice13 batch7454415_8.down
  apply suffixOfSlice13 batch7454415_10.down
  exact suffixEnd13 (i := 12) (by decide +kernel)

private def n7818045 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(31,1),(43,1)],7818045,14598144,82,primeAtlas.drop 12⟩
private abbrev c7818045 := children 5 n7818045
private def batch7818045_0 : PLift (childSlice13 (accepts 6) c7818045 0 3) := PLift.up <| by decide +kernel
private def batch7818045_3 : PLift (childSlice13 (accepts 6) c7818045 3 3) := PLift.up <| by decide +kernel
private def batch7818045_6 : PLift (childSlice13 (accepts 6) c7818045 6 2) := PLift.up <| by decide +kernel
private def batch7818045_8 : PLift (childSlice13 (accepts 6) c7818045 8 2) := PLift.up <| by decide +kernel
private def closed7818045 : PLift (accepts 7 n7818045 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch7818045_0.down
  apply suffixOfSlice13 batch7818045_3.down
  apply suffixOfSlice13 batch7818045_6.down
  apply suffixOfSlice13 batch7818045_8.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n8545305 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(31,1),(47,1)],8545305,15925248,82,primeAtlas.drop 13⟩
private abbrev c8545305 := children 5 n8545305
private def batch8545305_0 : PLift (childSlice13 (accepts 6) c8545305 0 1) := PLift.up <| by decide +kernel
private def batch8545305_1 : PLift (childSlice13 (accepts 6) c8545305 1 3) := PLift.up <| by decide +kernel
private def batch8545305_4 : PLift (childSlice13 (accepts 6) c8545305 4 2) := PLift.up <| by decide +kernel
private def batch8545305_6 : PLift (childSlice13 (accepts 6) c8545305 6 2) := PLift.up <| by decide +kernel
private def closed8545305 : PLift (accepts 7 n8545305 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch8545305_0.down
  apply suffixOfSlice13 batch8545305_1.down
  apply suffixOfSlice13 batch8545305_4.down
  apply suffixOfSlice13 batch8545305_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n9636195 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(31,1),(53,1)],9636195,17915904,82,primeAtlas.drop 14⟩
private abbrev c9636195 := children 5 n9636195
private def batch9636195_0 : PLift (childSlice13 (accepts 6) c9636195 0 3) := PLift.up <| by decide +kernel
private def batch9636195_3 : PLift (childSlice13 (accepts 6) c9636195 3 3) := PLift.up <| by decide +kernel
private def closed9636195 : PLift (accepts 7 n9636195 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch9636195_0.down
  apply suffixOfSlice13 batch9636195_3.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch181815_0 : PLift (childSlice13 (accepts 7) c181815 0 1) := PLift.up <| sliceOne13 (x := n6727155) (by decide +kernel) closed6727155.down
private def batch181815_1 : PLift (childSlice13 (accepts 7) c181815 1 1) := PLift.up <| by decide +kernel
private def batch181815_2 : PLift (childSlice13 (accepts 7) c181815 2 1) := PLift.up <| sliceOne13 (x := n7454415) (by decide +kernel) closed7454415.down
private def batch181815_3 : PLift (childSlice13 (accepts 7) c181815 3 1) := PLift.up <| by decide +kernel
private def batch181815_4 : PLift (childSlice13 (accepts 7) c181815 4 1) := PLift.up <| sliceOne13 (x := n7818045) (by decide +kernel) closed7818045.down
private def batch181815_5 : PLift (childSlice13 (accepts 7) c181815 5 1) := PLift.up <| sliceOne13 (x := n8545305) (by decide +kernel) closed8545305.down
private def batch181815_6 : PLift (childSlice13 (accepts 7) c181815 6 1) := PLift.up <| sliceOne13 (x := n9636195) (by decide +kernel) closed9636195.down
private def batch181815_7 : PLift (childSlice13 (accepts 7) c181815 7 1) := PLift.up <| by decide +kernel
private def batch181815_8 : PLift (childSlice13 (accepts 7) c181815 8 3) := PLift.up <| by decide +kernel
private def closed181815 : PLift (accepts 8 n181815 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch181815_0.down
  apply suffixOfSlice13 batch181815_1.down
  apply suffixOfSlice13 batch181815_2.down
  apply suffixOfSlice13 batch181815_3.down
  apply suffixOfSlice13 batch181815_4.down
  apply suffixOfSlice13 batch181815_5.down
  apply suffixOfSlice13 batch181815_6.down
  apply suffixOfSlice13 batch181815_7.down
  apply suffixOfSlice13 batch181815_8.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def n217005 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(37,1)],217005,393984,82,primeAtlas.drop 10⟩
private abbrev c217005 := children 6 n217005
private def n8897205 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(37,1),(41,1)],8897205,16547328,82,primeAtlas.drop 11⟩
private abbrev c8897205 := children 5 n8897205
private def batch8897205_0 : PLift (childSlice13 (accepts 6) c8897205 0 2) := PLift.up <| by decide +kernel
private def batch8897205_2 : PLift (childSlice13 (accepts 6) c8897205 2 1) := PLift.up <| by decide +kernel
private def batch8897205_3 : PLift (childSlice13 (accepts 6) c8897205 3 1) := PLift.up <| by decide +kernel
private def batch8897205_4 : PLift (childSlice13 (accepts 6) c8897205 4 1) := PLift.up <| by decide +kernel
private def batch8897205_5 : PLift (childSlice13 (accepts 6) c8897205 5 2) := PLift.up <| by decide +kernel
private def batch8897205_7 : PLift (childSlice13 (accepts 6) c8897205 7 3) := PLift.up <| by decide +kernel
private def closed8897205 : PLift (accepts 7 n8897205 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch8897205_0.down
  apply suffixOfSlice13 batch8897205_2.down
  apply suffixOfSlice13 batch8897205_3.down
  apply suffixOfSlice13 batch8897205_4.down
  apply suffixOfSlice13 batch8897205_5.down
  apply suffixOfSlice13 batch8897205_7.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n9331215 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(37,1),(43,1)],9331215,17335296,82,primeAtlas.drop 12⟩
private abbrev c9331215 := children 5 n9331215
private def batch9331215_0 : PLift (childSlice13 (accepts 6) c9331215 0 1) := PLift.up <| by decide +kernel
private def batch9331215_1 : PLift (childSlice13 (accepts 6) c9331215 1 1) := PLift.up <| by decide +kernel
private def batch9331215_2 : PLift (childSlice13 (accepts 6) c9331215 2 1) := PLift.up <| by decide +kernel
private def batch9331215_3 : PLift (childSlice13 (accepts 6) c9331215 3 2) := PLift.up <| by decide +kernel
private def batch9331215_5 : PLift (childSlice13 (accepts 6) c9331215 5 3) := PLift.up <| by decide +kernel
private def closed9331215 : PLift (accepts 7 n9331215 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch9331215_0.down
  apply suffixOfSlice13 batch9331215_1.down
  apply suffixOfSlice13 batch9331215_2.down
  apply suffixOfSlice13 batch9331215_3.down
  apply suffixOfSlice13 batch9331215_5.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n10199235 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(37,1),(47,1)],10199235,18911232,82,primeAtlas.drop 13⟩
private abbrev c10199235 := children 5 n10199235
private def batch10199235_0 : PLift (childSlice13 (accepts 6) c10199235 0 1) := PLift.up <| by decide +kernel
private def batch10199235_1 : PLift (childSlice13 (accepts 6) c10199235 1 1) := PLift.up <| by decide +kernel
private def batch10199235_2 : PLift (childSlice13 (accepts 6) c10199235 2 3) := PLift.up <| by decide +kernel
private def batch10199235_5 : PLift (childSlice13 (accepts 6) c10199235 5 1) := PLift.up <| by decide +kernel
private def closed10199235 : PLift (accepts 7 n10199235 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch10199235_0.down
  apply suffixOfSlice13 batch10199235_1.down
  apply suffixOfSlice13 batch10199235_2.down
  apply suffixOfSlice13 batch10199235_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n11501265 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(37,1),(53,1)],11501265,21275136,82,primeAtlas.drop 14⟩
private abbrev c11501265 := children 5 n11501265
private def batch11501265_0 : PLift (childSlice13 (accepts 6) c11501265 0 1) := PLift.up <| by decide +kernel
private def batch11501265_1 : PLift (childSlice13 (accepts 6) c11501265 1 4) := PLift.up <| by decide +kernel
private def closed11501265 : PLift (accepts 7 n11501265 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch11501265_0.down
  apply suffixOfSlice13 batch11501265_1.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch217005_0 : PLift (childSlice13 (accepts 7) c217005 0 1) := PLift.up <| sliceOne13 (x := n8897205) (by decide +kernel) closed8897205.down
private def batch217005_1 : PLift (childSlice13 (accepts 7) c217005 1 1) := PLift.up <| by decide +kernel
private def batch217005_2 : PLift (childSlice13 (accepts 7) c217005 2 1) := PLift.up <| sliceOne13 (x := n9331215) (by decide +kernel) closed9331215.down
private def batch217005_3 : PLift (childSlice13 (accepts 7) c217005 3 1) := PLift.up <| sliceOne13 (x := n10199235) (by decide +kernel) closed10199235.down
private def batch217005_4 : PLift (childSlice13 (accepts 7) c217005 4 1) := PLift.up <| sliceOne13 (x := n11501265) (by decide +kernel) closed11501265.down
private def batch217005_5 : PLift (childSlice13 (accepts 7) c217005 5 1) := PLift.up <| by decide +kernel
private def batch217005_6 : PLift (childSlice13 (accepts 7) c217005 6 2) := PLift.up <| by decide +kernel
private def closed217005 : PLift (accepts 8 n217005 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch217005_0.down
  apply suffixOfSlice13 batch217005_1.down
  apply suffixOfSlice13 batch217005_2.down
  apply suffixOfSlice13 batch217005_3.down
  apply suffixOfSlice13 batch217005_4.down
  apply suffixOfSlice13 batch217005_5.down
  apply suffixOfSlice13 batch217005_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n240465 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(41,1)],240465,435456,82,primeAtlas.drop 11⟩
private abbrev c240465 := children 6 n240465
private def n10339995 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(41,1),(43,1)],10339995,19160064,82,primeAtlas.drop 12⟩
private abbrev c10339995 := children 5 n10339995
private def batch10339995_0 : PLift (childSlice13 (accepts 6) c10339995 0 1) := PLift.up <| by decide +kernel
private def batch10339995_1 : PLift (childSlice13 (accepts 6) c10339995 1 1) := PLift.up <| by decide +kernel
private def batch10339995_2 : PLift (childSlice13 (accepts 6) c10339995 2 1) := PLift.up <| by decide +kernel
private def batch10339995_3 : PLift (childSlice13 (accepts 6) c10339995 3 3) := PLift.up <| by decide +kernel
private def batch10339995_6 : PLift (childSlice13 (accepts 6) c10339995 6 1) := PLift.up <| by decide +kernel
private def closed10339995 : PLift (accepts 7 n10339995 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch10339995_0.down
  apply suffixOfSlice13 batch10339995_1.down
  apply suffixOfSlice13 batch10339995_2.down
  apply suffixOfSlice13 batch10339995_3.down
  apply suffixOfSlice13 batch10339995_6.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n11301855 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(41,1),(47,1)],11301855,20901888,82,primeAtlas.drop 13⟩
private abbrev c11301855 := children 5 n11301855
private def batch11301855_0 : PLift (childSlice13 (accepts 6) c11301855 0 1) := PLift.up <| by decide +kernel
private def batch11301855_1 : PLift (childSlice13 (accepts 6) c11301855 1 1) := PLift.up <| by decide +kernel
private def batch11301855_2 : PLift (childSlice13 (accepts 6) c11301855 2 4) := PLift.up <| by decide +kernel
private def closed11301855 : PLift (accepts 7 n11301855 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch11301855_0.down
  apply suffixOfSlice13 batch11301855_1.down
  apply suffixOfSlice13 batch11301855_2.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch240465_0 : PLift (childSlice13 (accepts 7) c240465 0 1) := PLift.up <| sliceOne13 (x := n10339995) (by decide +kernel) closed10339995.down
private def batch240465_1 : PLift (childSlice13 (accepts 7) c240465 1 1) := PLift.up <| sliceOne13 (x := n11301855) (by decide +kernel) closed11301855.down
private def batch240465_2 : PLift (childSlice13 (accepts 7) c240465 2 1) := PLift.up <| by decide +kernel
private def batch240465_3 : PLift (childSlice13 (accepts 7) c240465 3 2) := PLift.up <| by decide +kernel
private def batch240465_5 : PLift (childSlice13 (accepts 7) c240465 5 1) := PLift.up <| by decide +kernel
private def closed240465 : PLift (accepts 8 n240465 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch240465_0.down
  apply suffixOfSlice13 batch240465_1.down
  apply suffixOfSlice13 batch240465_2.down
  apply suffixOfSlice13 batch240465_3.down
  apply suffixOfSlice13 batch240465_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n252195 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(43,1)],252195,456192,82,primeAtlas.drop 12⟩
private abbrev c252195 := children 6 n252195
private def n11853165 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(43,1),(47,1)],11853165,21897216,82,primeAtlas.drop 13⟩
private abbrev c11853165 := children 5 n11853165
private def batch11853165_0 : PLift (childSlice13 (accepts 6) c11853165 0 1) := PLift.up <| by decide +kernel
private def batch11853165_1 : PLift (childSlice13 (accepts 6) c11853165 1 2) := PLift.up <| by decide +kernel
private def batch11853165_3 : PLift (childSlice13 (accepts 6) c11853165 3 3) := PLift.up <| by decide +kernel
private def closed11853165 : PLift (accepts 7 n11853165 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch11853165_0.down
  apply suffixOfSlice13 batch11853165_1.down
  apply suffixOfSlice13 batch11853165_3.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch252195_0 : PLift (childSlice13 (accepts 7) c252195 0 1) := PLift.up <| sliceOne13 (x := n11853165) (by decide +kernel) closed11853165.down
private def batch252195_1 : PLift (childSlice13 (accepts 7) c252195 1 1) := PLift.up <| by decide +kernel
private def batch252195_2 : PLift (childSlice13 (accepts 7) c252195 2 2) := PLift.up <| by decide +kernel
private def closed252195 : PLift (accepts 8 n252195 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch252195_0.down
  apply suffixOfSlice13 batch252195_1.down
  apply suffixOfSlice13 batch252195_2.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def n275655 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(23,1),(47,1)],275655,497664,82,primeAtlas.drop 13⟩
private abbrev c275655 := children 6 n275655
private def batch275655_0 : PLift (childSlice13 (accepts 7) c275655 0 1) := PLift.up <| by decide +kernel
private def batch275655_1 : PLift (childSlice13 (accepts 7) c275655 1 2) := PLift.up <| by decide +kernel
private def closed275655 : PLift (accepts 8 n275655 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch275655_0.down
  apply suffixOfSlice13 batch275655_1.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch5865_0 : PLift (childSlice13 (accepts 8) c5865 0 2) := PLift.up <| by decide +kernel
private def batch5865_2 : PLift (childSlice13 (accepts 8) c5865 2 1) := PLift.up <| sliceOne13 (x := n181815) (by decide +kernel) closed181815.down
private def batch5865_3 : PLift (childSlice13 (accepts 8) c5865 3 1) := PLift.up <| by decide +kernel
private def batch5865_4 : PLift (childSlice13 (accepts 8) c5865 4 1) := PLift.up <| sliceOne13 (x := n217005) (by decide +kernel) closed217005.down
private def batch5865_5 : PLift (childSlice13 (accepts 8) c5865 5 1) := PLift.up <| by decide +kernel
private def batch5865_6 : PLift (childSlice13 (accepts 8) c5865 6 1) := PLift.up <| sliceOne13 (x := n240465) (by decide +kernel) closed240465.down
private def batch5865_7 : PLift (childSlice13 (accepts 8) c5865 7 1) := PLift.up <| sliceOne13 (x := n252195) (by decide +kernel) closed252195.down
private def batch5865_8 : PLift (childSlice13 (accepts 8) c5865 8 1) := PLift.up <| sliceOne13 (x := n275655) (by decide +kernel) closed275655.down
private def batch5865_9 : PLift (childSlice13 (accepts 8) c5865 9 1) := PLift.up <| by decide +kernel
private def closed5865 : PLift (accepts 9 n5865 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch5865_0.down
  apply suffixOfSlice13 batch5865_2.down
  apply suffixOfSlice13 batch5865_3.down
  apply suffixOfSlice13 batch5865_4.down
  apply suffixOfSlice13 batch5865_5.down
  apply suffixOfSlice13 batch5865_6.down
  apply suffixOfSlice13 batch5865_7.down
  apply suffixOfSlice13 batch5865_8.down
  apply suffixOfSlice13 batch5865_9.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n7905 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(31,1)],7905,13824,0,primeAtlas.drop 9⟩
private abbrev c7905 := children 7 n7905
private def n292485 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(31,1),(37,1)],292485,525312,96,primeAtlas.drop 10⟩
private abbrev c292485 := children 6 n292485
private def n11991885 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(31,1),(37,1),(41,1)],11991885,22063104,96,primeAtlas.drop 11⟩
private abbrev c11991885 := children 5 n11991885
private def batch11991885_0 : PLift (childSlice13 (accepts 6) c11991885 0 2) := PLift.up <| by decide +kernel
private def batch11991885_2 : PLift (childSlice13 (accepts 6) c11991885 2 1) := PLift.up <| by decide +kernel
private def batch11991885_3 : PLift (childSlice13 (accepts 6) c11991885 3 2) := PLift.up <| by decide +kernel
private def batch11991885_5 : PLift (childSlice13 (accepts 6) c11991885 5 3) := PLift.up <| by decide +kernel
private def closed11991885 : PLift (accepts 7 n11991885 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch11991885_0.down
  apply suffixOfSlice13 batch11991885_2.down
  apply suffixOfSlice13 batch11991885_3.down
  apply suffixOfSlice13 batch11991885_5.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n12576855 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(31,1),(37,1),(43,1)],12576855,23113728,96,primeAtlas.drop 12⟩
private abbrev c12576855 := children 5 n12576855
private def batch12576855_0 : PLift (childSlice13 (accepts 6) c12576855 0 1) := PLift.up <| by decide +kernel
private def batch12576855_1 : PLift (childSlice13 (accepts 6) c12576855 1 2) := PLift.up <| by decide +kernel
private def batch12576855_3 : PLift (childSlice13 (accepts 6) c12576855 3 2) := PLift.up <| by decide +kernel
private def closed12576855 : PLift (accepts 7 n12576855 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch12576855_0.down
  apply suffixOfSlice13 batch12576855_1.down
  apply suffixOfSlice13 batch12576855_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch292485_0 : PLift (childSlice13 (accepts 7) c292485 0 1) := PLift.up <| sliceOne13 (x := n11991885) (by decide +kernel) closed11991885.down
private def batch292485_1 : PLift (childSlice13 (accepts 7) c292485 1 1) := PLift.up <| by decide +kernel
private def batch292485_2 : PLift (childSlice13 (accepts 7) c292485 2 1) := PLift.up <| sliceOne13 (x := n12576855) (by decide +kernel) closed12576855.down
private def batch292485_3 : PLift (childSlice13 (accepts 7) c292485 3 1) := PLift.up <| by decide +kernel
private def batch292485_4 : PLift (childSlice13 (accepts 7) c292485 4 2) := PLift.up <| by decide +kernel
private def closed292485 : PLift (accepts 8 n292485 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch292485_0.down
  apply suffixOfSlice13 batch292485_1.down
  apply suffixOfSlice13 batch292485_2.down
  apply suffixOfSlice13 batch292485_3.down
  apply suffixOfSlice13 batch292485_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n324105 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(31,1),(41,1)],324105,580608,44,primeAtlas.drop 11⟩
private abbrev c324105 := children 6 n324105
private def n13936515 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(31,1),(41,1),(43,1)],13936515,25546752,44,primeAtlas.drop 12⟩
private abbrev c13936515 := children 5 n13936515
private def batch13936515_0 : PLift (childSlice13 (accepts 6) c13936515 0 1) := PLift.up <| by decide +kernel
private def batch13936515_1 : PLift (childSlice13 (accepts 6) c13936515 1 4) := PLift.up <| by decide +kernel
private def closed13936515 : PLift (accepts 7 n13936515 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch13936515_0.down
  apply suffixOfSlice13 batch13936515_1.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch324105_0 : PLift (childSlice13 (accepts 7) c324105 0 1) := PLift.up <| sliceOne13 (x := n13936515) (by decide +kernel) closed13936515.down
private def batch324105_1 : PLift (childSlice13 (accepts 7) c324105 1 1) := PLift.up <| by decide +kernel
private def batch324105_2 : PLift (childSlice13 (accepts 7) c324105 2 2) := PLift.up <| by decide +kernel
private def closed324105 : PLift (accepts 8 n324105 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch324105_0.down
  apply suffixOfSlice13 batch324105_1.down
  apply suffixOfSlice13 batch324105_2.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch7905_0 : PLift (childSlice13 (accepts 8) c7905 0 1) := PLift.up <| sliceOne13 (x := n292485) (by decide +kernel) closed292485.down
private def batch7905_1 : PLift (childSlice13 (accepts 8) c7905 1 1) := PLift.up <| by decide +kernel
private def batch7905_2 : PLift (childSlice13 (accepts 8) c7905 2 1) := PLift.up <| sliceOne13 (x := n324105) (by decide +kernel) closed324105.down
private def batch7905_3 : PLift (childSlice13 (accepts 8) c7905 3 1) := PLift.up <| by decide +kernel
private def batch7905_4 : PLift (childSlice13 (accepts 8) c7905 4 1) := PLift.up <| by decide +kernel
private def closed7905 : PLift (accepts 9 n7905 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch7905_0.down
  apply suffixOfSlice13 batch7905_1.down
  apply suffixOfSlice13 batch7905_2.down
  apply suffixOfSlice13 batch7905_3.down
  apply suffixOfSlice13 batch7905_4.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n9435 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(37,1)],9435,16416,0,primeAtlas.drop 10⟩
private abbrev c9435 := children 7 n9435
private def n386835 : KernelNode13 := ⟨[(3,1),(5,1),(17,1),(37,1),(41,1)],386835,689472,81,primeAtlas.drop 11⟩
private abbrev c386835 := children 6 n386835
private def batch386835_0 : PLift (childSlice13 (accepts 7) c386835 0 1) := PLift.up <| by decide +kernel
private def batch386835_1 : PLift (childSlice13 (accepts 7) c386835 1 1) := PLift.up <| by decide +kernel
private def batch386835_2 : PLift (childSlice13 (accepts 7) c386835 2 1) := PLift.up <| by decide +kernel
private def closed386835 : PLift (accepts 8 n386835 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch386835_0.down
  apply suffixOfSlice13 batch386835_1.down
  apply suffixOfSlice13 batch386835_2.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch9435_0 : PLift (childSlice13 (accepts 8) c9435 0 1) := PLift.up <| sliceOne13 (x := n386835) (by decide +kernel) closed386835.down
private def batch9435_1 : PLift (childSlice13 (accepts 8) c9435 1 1) := PLift.up <| by decide +kernel
private def batch9435_2 : PLift (childSlice13 (accepts 8) c9435 2 1) := PLift.up <| by decide +kernel
private def closed9435 : PLift (accepts 9 n9435 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch9435_0.down
  apply suffixOfSlice13 batch9435_1.down
  apply suffixOfSlice13 batch9435_2.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch255_0 : PLift (childSlice13 (accepts 9) c255 0 1) := PLift.up <| sliceOne13 (x := n4845) (by decide +kernel) closed4845.down
private def batch255_1 : PLift (childSlice13 (accepts 9) c255 1 2) := PLift.up <| by decide +kernel
private def batch255_3 : PLift (childSlice13 (accepts 9) c255 3 1) := PLift.up <| sliceOne13 (x := n5865) (by decide +kernel) closed5865.down
private def batch255_4 : PLift (childSlice13 (accepts 9) c255 4 3) := PLift.up <| by decide +kernel
private def batch255_7 : PLift (childSlice13 (accepts 9) c255 7 1) := PLift.up <| sliceOne13 (x := n7905) (by decide +kernel) closed7905.down
private def batch255_8 : PLift (childSlice13 (accepts 9) c255 8 1) := PLift.up <| by decide +kernel
private def batch255_9 : PLift (childSlice13 (accepts 9) c255 9 1) := PLift.up <| sliceOne13 (x := n9435) (by decide +kernel) closed9435.down
private def batch255_10 : PLift (childSlice13 (accepts 9) c255 10 1) := PLift.up <| by decide +kernel
private def closed255 : PLift (accepts 10 n255 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch255_0.down
  apply suffixOfSlice13 batch255_1.down
  apply suffixOfSlice13 batch255_3.down
  apply suffixOfSlice13 batch255_4.down
  apply suffixOfSlice13 batch255_7.down
  apply suffixOfSlice13 batch255_8.down
  apply suffixOfSlice13 batch255_9.down
  apply suffixOfSlice13 batch255_10.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def n4335 : KernelNode13 := ⟨[(3,1),(5,1),(17,2)],4335,7368,0,primeAtlas.drop 5⟩
private abbrev c4335 := children 8 n4335
private def batch4335_0 : PLift (childSlice13 (accepts 9) c4335 0 3) := PLift.up <| by decide +kernel
private def batch4335_3 : PLift (childSlice13 (accepts 9) c4335 3 3) := PLift.up <| by decide +kernel
private def closed4335 : PLift (accepts 10 n4335 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch4335_0.down
  apply suffixOfSlice13 batch4335_3.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n285 : KernelNode13 := ⟨[(3,1),(5,1),(19,1)],285,480,0,primeAtlas.drop 6⟩
private abbrev c285 := children 8 n285
private def n6555 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1)],6555,11520,0,primeAtlas.drop 7⟩
private abbrev c6555 := children 7 n6555
private def n203205 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(31,1)],203205,368640,68,primeAtlas.drop 9⟩
private abbrev c203205 := children 6 n203205
private def n8331405 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(31,1),(41,1)],8331405,15482880,68,primeAtlas.drop 11⟩
private abbrev c8331405 := children 5 n8331405
private def n358250415 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(31,1),(41,1),(43,1)],358250415,681246720,68,primeAtlas.drop 12⟩
private abbrev c358250415 := children 4 n358250415
private def batch358250415_0 : PLift (childSlice13 (accepts 5) c358250415 0 12) := PLift.up <| by decide +kernel
private def batch358250415_12 : PLift (childSlice13 (accepts 5) c358250415 12 2) := PLift.up <| by decide +kernel
private def closed358250415 : PLift (accepts 6 n358250415 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch358250415_0.down
  apply suffixOfSlice13 batch358250415_12.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def batch8331405_0 : PLift (childSlice13 (accepts 6) c8331405 0 1) := PLift.up <| sliceOne13 (x := n358250415) (by decide +kernel) closed358250415.down
private def batch8331405_1 : PLift (childSlice13 (accepts 6) c8331405 1 1) := PLift.up <| by decide +kernel
private def batch8331405_2 : PLift (childSlice13 (accepts 6) c8331405 2 1) := PLift.up <| by decide +kernel
private def batch8331405_3 : PLift (childSlice13 (accepts 6) c8331405 3 1) := PLift.up <| by decide +kernel
private def batch8331405_4 : PLift (childSlice13 (accepts 6) c8331405 4 2) := PLift.up <| by decide +kernel
private def batch8331405_6 : PLift (childSlice13 (accepts 6) c8331405 6 2) := PLift.up <| by decide +kernel
private def batch8331405_8 : PLift (childSlice13 (accepts 6) c8331405 8 2) := PLift.up <| by decide +kernel
private def closed8331405 : PLift (accepts 7 n8331405 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch8331405_0.down
  apply suffixOfSlice13 batch8331405_1.down
  apply suffixOfSlice13 batch8331405_2.down
  apply suffixOfSlice13 batch8331405_3.down
  apply suffixOfSlice13 batch8331405_4.down
  apply suffixOfSlice13 batch8331405_6.down
  apply suffixOfSlice13 batch8331405_8.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n8737815 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(31,1),(43,1)],8737815,16220160,68,primeAtlas.drop 12⟩
private abbrev c8737815 := children 5 n8737815
private def batch8737815_0 : PLift (childSlice13 (accepts 6) c8737815 0 1) := PLift.up <| by decide +kernel
private def batch8737815_1 : PLift (childSlice13 (accepts 6) c8737815 1 1) := PLift.up <| by decide +kernel
private def batch8737815_2 : PLift (childSlice13 (accepts 6) c8737815 2 2) := PLift.up <| by decide +kernel
private def batch8737815_4 : PLift (childSlice13 (accepts 6) c8737815 4 2) := PLift.up <| by decide +kernel
private def batch8737815_6 : PLift (childSlice13 (accepts 6) c8737815 6 2) := PLift.up <| by decide +kernel
private def closed8737815 : PLift (accepts 7 n8737815 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch8737815_0.down
  apply suffixOfSlice13 batch8737815_1.down
  apply suffixOfSlice13 batch8737815_2.down
  apply suffixOfSlice13 batch8737815_4.down
  apply suffixOfSlice13 batch8737815_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n9550635 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(31,1),(47,1)],9550635,17694720,68,primeAtlas.drop 13⟩
private abbrev c9550635 := children 5 n9550635
private def batch9550635_0 : PLift (childSlice13 (accepts 6) c9550635 0 1) := PLift.up <| by decide +kernel
private def batch9550635_1 : PLift (childSlice13 (accepts 6) c9550635 1 2) := PLift.up <| by decide +kernel
private def batch9550635_3 : PLift (childSlice13 (accepts 6) c9550635 3 3) := PLift.up <| by decide +kernel
private def closed9550635 : PLift (accepts 7 n9550635 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch9550635_0.down
  apply suffixOfSlice13 batch9550635_1.down
  apply suffixOfSlice13 batch9550635_3.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n10769865 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(31,1),(53,1)],10769865,19906560,68,primeAtlas.drop 14⟩
private abbrev c10769865 := children 5 n10769865
private def batch10769865_0 : PLift (childSlice13 (accepts 6) c10769865 0 3) := PLift.up <| by decide +kernel
private def batch10769865_3 : PLift (childSlice13 (accepts 6) c10769865 3 2) := PLift.up <| by decide +kernel
private def closed10769865 : PLift (accepts 7 n10769865 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch10769865_0.down
  apply suffixOfSlice13 batch10769865_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch203205_0 : PLift (childSlice13 (accepts 7) c203205 0 2) := PLift.up <| by decide +kernel
private def batch203205_2 : PLift (childSlice13 (accepts 7) c203205 2 1) := PLift.up <| sliceOne13 (x := n8331405) (by decide +kernel) closed8331405.down
private def batch203205_3 : PLift (childSlice13 (accepts 7) c203205 3 1) := PLift.up <| by decide +kernel
private def batch203205_4 : PLift (childSlice13 (accepts 7) c203205 4 1) := PLift.up <| sliceOne13 (x := n8737815) (by decide +kernel) closed8737815.down
private def batch203205_5 : PLift (childSlice13 (accepts 7) c203205 5 1) := PLift.up <| sliceOne13 (x := n9550635) (by decide +kernel) closed9550635.down
private def batch203205_6 : PLift (childSlice13 (accepts 7) c203205 6 1) := PLift.up <| sliceOne13 (x := n10769865) (by decide +kernel) closed10769865.down
private def batch203205_7 : PLift (childSlice13 (accepts 7) c203205 7 3) := PLift.up <| by decide +kernel
private def closed203205 : PLift (accepts 8 n203205 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch203205_0.down
  apply suffixOfSlice13 batch203205_2.down
  apply suffixOfSlice13 batch203205_3.down
  apply suffixOfSlice13 batch203205_4.down
  apply suffixOfSlice13 batch203205_5.down
  apply suffixOfSlice13 batch203205_6.down
  apply suffixOfSlice13 batch203205_7.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n268755 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(41,1)],268755,483840,72,primeAtlas.drop 11⟩
private abbrev c268755 := children 6 n268755
private def n11556465 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(41,1),(43,1)],11556465,21288960,72,primeAtlas.drop 12⟩
private abbrev c11556465 := children 5 n11556465
private def batch11556465_0 : PLift (childSlice13 (accepts 6) c11556465 0 1) := PLift.up <| by decide +kernel
private def batch11556465_1 : PLift (childSlice13 (accepts 6) c11556465 1 1) := PLift.up <| by decide +kernel
private def batch11556465_2 : PLift (childSlice13 (accepts 6) c11556465 2 2) := PLift.up <| by decide +kernel
private def batch11556465_4 : PLift (childSlice13 (accepts 6) c11556465 4 2) := PLift.up <| by decide +kernel
private def closed11556465 : PLift (accepts 7 n11556465 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch11556465_0.down
  apply suffixOfSlice13 batch11556465_1.down
  apply suffixOfSlice13 batch11556465_2.down
  apply suffixOfSlice13 batch11556465_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n12631485 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(41,1),(47,1)],12631485,23224320,72,primeAtlas.drop 13⟩
private abbrev c12631485 := children 5 n12631485
private def batch12631485_0 : PLift (childSlice13 (accepts 6) c12631485 0 2) := PLift.up <| by decide +kernel
private def batch12631485_2 : PLift (childSlice13 (accepts 6) c12631485 2 3) := PLift.up <| by decide +kernel
private def closed12631485 : PLift (accepts 7 n12631485 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch12631485_0.down
  apply suffixOfSlice13 batch12631485_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch268755_0 : PLift (childSlice13 (accepts 7) c268755 0 1) := PLift.up <| sliceOne13 (x := n11556465) (by decide +kernel) closed11556465.down
private def batch268755_1 : PLift (childSlice13 (accepts 7) c268755 1 1) := PLift.up <| sliceOne13 (x := n12631485) (by decide +kernel) closed12631485.down
private def batch268755_2 : PLift (childSlice13 (accepts 7) c268755 2 1) := PLift.up <| by decide +kernel
private def batch268755_3 : PLift (childSlice13 (accepts 7) c268755 3 2) := PLift.up <| by decide +kernel
private def closed268755 : PLift (accepts 8 n268755 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch268755_0.down
  apply suffixOfSlice13 batch268755_1.down
  apply suffixOfSlice13 batch268755_2.down
  apply suffixOfSlice13 batch268755_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n281865 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(43,1)],281865,506880,57,primeAtlas.drop 12⟩
private abbrev c281865 := children 6 n281865
private def n13247655 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(23,1),(43,1),(47,1)],13247655,24330240,57,primeAtlas.drop 13⟩
private abbrev c13247655 := children 5 n13247655
private def batch13247655_0 : PLift (childSlice13 (accepts 6) c13247655 0 2) := PLift.up <| by decide +kernel
private def batch13247655_2 : PLift (childSlice13 (accepts 6) c13247655 2 2) := PLift.up <| by decide +kernel
private def closed13247655 : PLift (accepts 7 n13247655 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch13247655_0.down
  apply suffixOfSlice13 batch13247655_2.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch281865_0 : PLift (childSlice13 (accepts 7) c281865 0 1) := PLift.up <| sliceOne13 (x := n13247655) (by decide +kernel) closed13247655.down
private def batch281865_1 : PLift (childSlice13 (accepts 7) c281865 1 1) := PLift.up <| by decide +kernel
private def batch281865_2 : PLift (childSlice13 (accepts 7) c281865 2 1) := PLift.up <| by decide +kernel
private def closed281865 : PLift (accepts 8 n281865 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch281865_0.down
  apply suffixOfSlice13 batch281865_1.down
  apply suffixOfSlice13 batch281865_2.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch6555_0 : PLift (childSlice13 (accepts 8) c6555 0 2) := PLift.up <| by decide +kernel
private def batch6555_2 : PLift (childSlice13 (accepts 8) c6555 2 1) := PLift.up <| sliceOne13 (x := n203205) (by decide +kernel) closed203205.down
private def batch6555_3 : PLift (childSlice13 (accepts 8) c6555 3 3) := PLift.up <| by decide +kernel
private def batch6555_6 : PLift (childSlice13 (accepts 8) c6555 6 1) := PLift.up <| sliceOne13 (x := n268755) (by decide +kernel) closed268755.down
private def batch6555_7 : PLift (childSlice13 (accepts 8) c6555 7 1) := PLift.up <| sliceOne13 (x := n281865) (by decide +kernel) closed281865.down
private def batch6555_8 : PLift (childSlice13 (accepts 8) c6555 8 1) := PLift.up <| by decide +kernel
private def batch6555_9 : PLift (childSlice13 (accepts 8) c6555 9 1) := PLift.up <| by decide +kernel
private def closed6555 : PLift (accepts 9 n6555 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch6555_0.down
  apply suffixOfSlice13 batch6555_2.down
  apply suffixOfSlice13 batch6555_3.down
  apply suffixOfSlice13 batch6555_6.down
  apply suffixOfSlice13 batch6555_7.down
  apply suffixOfSlice13 batch6555_8.down
  apply suffixOfSlice13 batch6555_9.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n8835 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(31,1)],8835,15360,0,primeAtlas.drop 9⟩
private abbrev c8835 := children 7 n8835
private def n362235 : KernelNode13 := ⟨[(3,1),(5,1),(19,1),(31,1),(41,1)],362235,645120,106,primeAtlas.drop 11⟩
private abbrev c362235 := children 6 n362235
private def batch362235_0 : PLift (childSlice13 (accepts 7) c362235 0 1) := PLift.up <| by decide +kernel
private def batch362235_1 : PLift (childSlice13 (accepts 7) c362235 1 2) := PLift.up <| by decide +kernel
private def closed362235 : PLift (accepts 8 n362235 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch362235_0.down
  apply suffixOfSlice13 batch362235_1.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch8835_0 : PLift (childSlice13 (accepts 8) c8835 0 2) := PLift.up <| by decide +kernel
private def batch8835_2 : PLift (childSlice13 (accepts 8) c8835 2 1) := PLift.up <| sliceOne13 (x := n362235) (by decide +kernel) closed362235.down
private def batch8835_3 : PLift (childSlice13 (accepts 8) c8835 3 1) := PLift.up <| by decide +kernel
private def batch8835_4 : PLift (childSlice13 (accepts 8) c8835 4 1) := PLift.up <| by decide +kernel
private def closed8835 : PLift (accepts 9 n8835 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch8835_0.down
  apply suffixOfSlice13 batch8835_2.down
  apply suffixOfSlice13 batch8835_3.down
  apply suffixOfSlice13 batch8835_4.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch285_0 : PLift (childSlice13 (accepts 9) c285 0 1) := PLift.up <| sliceOne13 (x := n6555) (by decide +kernel) closed6555.down
private def batch285_1 : PLift (childSlice13 (accepts 9) c285 1 1) := PLift.up <| by decide +kernel
private def batch285_2 : PLift (childSlice13 (accepts 9) c285 2 2) := PLift.up <| by decide +kernel
private def batch285_4 : PLift (childSlice13 (accepts 9) c285 4 1) := PLift.up <| sliceOne13 (x := n8835) (by decide +kernel) closed8835.down
private def batch285_5 : PLift (childSlice13 (accepts 9) c285 5 3) := PLift.up <| by decide +kernel
private def closed285 : PLift (accepts 10 n285 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch285_0.down
  apply suffixOfSlice13 batch285_1.down
  apply suffixOfSlice13 batch285_2.down
  apply suffixOfSlice13 batch285_4.down
  apply suffixOfSlice13 batch285_5.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n345 : KernelNode13 := ⟨[(3,1),(5,1),(23,1)],345,576,0,primeAtlas.drop 7⟩
private abbrev c345 := children 8 n345
private def n10695 : KernelNode13 := ⟨[(3,1),(5,1),(23,1),(31,1)],10695,18432,0,primeAtlas.drop 9⟩
private abbrev c10695 := children 7 n10695
private def n395715 : KernelNode13 := ⟨[(3,1),(5,1),(23,1),(31,1),(37,1)],395715,700416,83,primeAtlas.drop 10⟩
private abbrev c395715 := children 6 n395715
private def batch395715_0 : PLift (childSlice13 (accepts 7) c395715 0 1) := PLift.up <| by decide +kernel
private def batch395715_1 : PLift (childSlice13 (accepts 7) c395715 1 1) := PLift.up <| by decide +kernel
private def batch395715_2 : PLift (childSlice13 (accepts 7) c395715 2 1) := PLift.up <| by decide +kernel
private def closed395715 : PLift (accepts 8 n395715 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch395715_0.down
  apply suffixOfSlice13 batch395715_1.down
  apply suffixOfSlice13 batch395715_2.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch10695_0 : PLift (childSlice13 (accepts 8) c10695 0 1) := PLift.up <| sliceOne13 (x := n395715) (by decide +kernel) closed395715.down
private def batch10695_1 : PLift (childSlice13 (accepts 8) c10695 1 1) := PLift.up <| by decide +kernel
private def batch10695_2 : PLift (childSlice13 (accepts 8) c10695 2 1) := PLift.up <| by decide +kernel
private def closed10695 : PLift (accepts 9 n10695 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch10695_0.down
  apply suffixOfSlice13 batch10695_1.down
  apply suffixOfSlice13 batch10695_2.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch345_0 : PLift (childSlice13 (accepts 9) c345 0 2) := PLift.up <| by decide +kernel
private def batch345_2 : PLift (childSlice13 (accepts 9) c345 2 1) := PLift.up <| sliceOne13 (x := n10695) (by decide +kernel) closed10695.down
private def batch345_3 : PLift (childSlice13 (accepts 9) c345 3 2) := PLift.up <| by decide +kernel
private def closed345 : PLift (accepts 10 n345 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch345_0.down
  apply suffixOfSlice13 batch345_2.down
  apply suffixOfSlice13 batch345_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch15_0 : PLift (childSlice13 (accepts 10) c15 0 1) := PLift.up <| sliceOne13 (x := n105) (by decide +kernel) closed105.down
private def batch15_1 : PLift (childSlice13 (accepts 10) c15 1 1) := PLift.up <| sliceOne13 (x := n735) (by decide +kernel) closed735.down
private def batch15_2 : PLift (childSlice13 (accepts 10) c15 2 1) := PLift.up <| by decide +kernel
private def batch15_3 : PLift (childSlice13 (accepts 10) c15 3 4) := PLift.up <| by decide +kernel
private def batch15_7 : PLift (childSlice13 (accepts 10) c15 7 1) := PLift.up <| sliceOne13 (x := n165) (by decide +kernel) closed165.down
private def batch15_8 : PLift (childSlice13 (accepts 10) c15 8 1) := PLift.up <| sliceOne13 (x := n1815) (by decide +kernel) closed1815.down
private def batch15_9 : PLift (childSlice13 (accepts 10) c15 9 1) := PLift.up <| by decide +kernel
private def batch15_10 : PLift (childSlice13 (accepts 10) c15 10 2) := PLift.up <| by decide +kernel
private def batch15_12 : PLift (childSlice13 (accepts 10) c15 12 1) := PLift.up <| sliceOne13 (x := n195) (by decide +kernel) closed195.down
private def batch15_13 : PLift (childSlice13 (accepts 10) c15 13 1) := PLift.up <| by decide +kernel
private def batch15_14 : PLift (childSlice13 (accepts 10) c15 14 2) := PLift.up <| by decide +kernel
private def batch15_16 : PLift (childSlice13 (accepts 10) c15 16 1) := PLift.up <| sliceOne13 (x := n255) (by decide +kernel) closed255.down
private def batch15_17 : PLift (childSlice13 (accepts 10) c15 17 1) := PLift.up <| sliceOne13 (x := n4335) (by decide +kernel) closed4335.down
private def batch15_18 : PLift (childSlice13 (accepts 10) c15 18 1) := PLift.up <| by decide +kernel
private def batch15_19 : PLift (childSlice13 (accepts 10) c15 19 1) := PLift.up <| sliceOne13 (x := n285) (by decide +kernel) closed285.down
private def batch15_20 : PLift (childSlice13 (accepts 10) c15 20 1) := PLift.up <| by decide +kernel
private def batch15_21 : PLift (childSlice13 (accepts 10) c15 21 1) := PLift.up <| sliceOne13 (x := n345) (by decide +kernel) closed345.down
private def batch15_22 : PLift (childSlice13 (accepts 10) c15 22 2) := PLift.up <| by decide +kernel
private def batch15_24 : PLift (childSlice13 (accepts 10) c15 24 1) := PLift.up <| by decide +kernel
private def closed15 : PLift (accepts 11 n15 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch15_0.down
  apply suffixOfSlice13 batch15_1.down
  apply suffixOfSlice13 batch15_2.down
  apply suffixOfSlice13 batch15_3.down
  apply suffixOfSlice13 batch15_7.down
  apply suffixOfSlice13 batch15_8.down
  apply suffixOfSlice13 batch15_9.down
  apply suffixOfSlice13 batch15_10.down
  apply suffixOfSlice13 batch15_12.down
  apply suffixOfSlice13 batch15_13.down
  apply suffixOfSlice13 batch15_14.down
  apply suffixOfSlice13 batch15_16.down
  apply suffixOfSlice13 batch15_17.down
  apply suffixOfSlice13 batch15_18.down
  apply suffixOfSlice13 batch15_19.down
  apply suffixOfSlice13 batch15_20.down
  apply suffixOfSlice13 batch15_21.down
  apply suffixOfSlice13 batch15_22.down
  apply suffixOfSlice13 batch15_24.down
  exact suffixEnd13 (i := 25) (by decide +kernel)

private def n75 : KernelNode13 := ⟨[(3,1),(5,2)],75,124,0,primeAtlas.drop 1⟩
private abbrev c75 := children 9 n75
private def n825 : KernelNode13 := ⟨[(3,1),(5,2),(11,1)],825,1488,0,primeAtlas.drop 3⟩
private abbrev c825 := children 8 n825
private def batch825_0 : PLift (childSlice13 (accepts 9) c825 0 12) := PLift.up <| by decide +kernel
private def batch825_12 : PLift (childSlice13 (accepts 9) c825 12 5) := PLift.up <| by decide +kernel
private def closed825 : PLift (accepts 10 n825 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch825_0.down
  apply suffixOfSlice13 batch825_12.down
  exact suffixEnd13 (i := 17) (by decide +kernel)

private def n975 : KernelNode13 := ⟨[(3,1),(5,2),(13,1)],975,1736,0,primeAtlas.drop 4⟩
private abbrev c975 := children 8 n975
private def batch975_0 : PLift (childSlice13 (accepts 9) c975 0 12) := PLift.up <| by decide +kernel
private def batch975_12 : PLift (childSlice13 (accepts 9) c975 12 1) := PLift.up <| by decide +kernel
private def closed975 : PLift (accepts 10 n975 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch975_0.down
  apply suffixOfSlice13 batch975_12.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def n1275 : KernelNode13 := ⟨[(3,1),(5,2),(17,1)],1275,2232,0,primeAtlas.drop 5⟩
private abbrev c1275 := children 8 n1275
private def batch1275_0 : PLift (childSlice13 (accepts 9) c1275 0 1) := PLift.up <| by decide +kernel
private def batch1275_1 : PLift (childSlice13 (accepts 9) c1275 1 4) := PLift.up <| by decide +kernel
private def batch1275_5 : PLift (childSlice13 (accepts 9) c1275 5 3) := PLift.up <| by decide +kernel
private def closed1275 : PLift (accepts 10 n1275 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch1275_0.down
  apply suffixOfSlice13 batch1275_1.down
  apply suffixOfSlice13 batch1275_5.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n1425 : KernelNode13 := ⟨[(3,1),(5,2),(19,1)],1425,2480,0,primeAtlas.drop 6⟩
private abbrev c1425 := children 8 n1425
private def batch1425_0 : PLift (childSlice13 (accepts 9) c1425 0 2) := PLift.up <| by decide +kernel
private def batch1425_2 : PLift (childSlice13 (accepts 9) c1425 2 2) := PLift.up <| by decide +kernel
private def batch1425_4 : PLift (childSlice13 (accepts 9) c1425 4 2) := PLift.up <| by decide +kernel
private def closed1425 : PLift (accepts 10 n1425 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch1425_0.down
  apply suffixOfSlice13 batch1425_2.down
  apply suffixOfSlice13 batch1425_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch75_0 : PLift (childSlice13 (accepts 10) c75 0 1) := PLift.up <| by decide +kernel
private def batch75_1 : PLift (childSlice13 (accepts 10) c75 1 5) := PLift.up <| by decide +kernel
private def batch75_6 : PLift (childSlice13 (accepts 10) c75 6 1) := PLift.up <| sliceOne13 (x := n825) (by decide +kernel) closed825.down
private def batch75_7 : PLift (childSlice13 (accepts 10) c75 7 1) := PLift.up <| by decide +kernel
private def batch75_8 : PLift (childSlice13 (accepts 10) c75 8 2) := PLift.up <| by decide +kernel
private def batch75_10 : PLift (childSlice13 (accepts 10) c75 10 1) := PLift.up <| sliceOne13 (x := n975) (by decide +kernel) closed975.down
private def batch75_11 : PLift (childSlice13 (accepts 10) c75 11 2) := PLift.up <| by decide +kernel
private def batch75_13 : PLift (childSlice13 (accepts 10) c75 13 1) := PLift.up <| sliceOne13 (x := n1275) (by decide +kernel) closed1275.down
private def batch75_14 : PLift (childSlice13 (accepts 10) c75 14 1) := PLift.up <| by decide +kernel
private def batch75_15 : PLift (childSlice13 (accepts 10) c75 15 1) := PLift.up <| sliceOne13 (x := n1425) (by decide +kernel) closed1425.down
private def batch75_16 : PLift (childSlice13 (accepts 10) c75 16 1) := PLift.up <| by decide +kernel
private def batch75_17 : PLift (childSlice13 (accepts 10) c75 17 1) := PLift.up <| by decide +kernel
private def batch75_18 : PLift (childSlice13 (accepts 10) c75 18 1) := PLift.up <| by decide +kernel
private def batch75_19 : PLift (childSlice13 (accepts 10) c75 19 1) := PLift.up <| by decide +kernel
private def closed75 : PLift (accepts 11 n75 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch75_0.down
  apply suffixOfSlice13 batch75_1.down
  apply suffixOfSlice13 batch75_6.down
  apply suffixOfSlice13 batch75_7.down
  apply suffixOfSlice13 batch75_8.down
  apply suffixOfSlice13 batch75_10.down
  apply suffixOfSlice13 batch75_11.down
  apply suffixOfSlice13 batch75_13.down
  apply suffixOfSlice13 batch75_14.down
  apply suffixOfSlice13 batch75_15.down
  apply suffixOfSlice13 batch75_16.down
  apply suffixOfSlice13 batch75_17.down
  apply suffixOfSlice13 batch75_18.down
  apply suffixOfSlice13 batch75_19.down
  exact suffixEnd13 (i := 20) (by decide +kernel)

private def n375 : KernelNode13 := ⟨[(3,1),(5,3)],375,624,0,primeAtlas.drop 1⟩
private abbrev c375 := children 9 n375
private def batch375_0 : PLift (childSlice13 (accepts 10) c375 0 5) := PLift.up <| by decide +kernel
private def batch375_5 : PLift (childSlice13 (accepts 10) c375 5 1) := PLift.up <| by decide +kernel
private def batch375_6 : PLift (childSlice13 (accepts 10) c375 6 2) := PLift.up <| by decide +kernel
private def batch375_8 : PLift (childSlice13 (accepts 10) c375 8 1) := PLift.up <| by decide +kernel
private def batch375_9 : PLift (childSlice13 (accepts 10) c375 9 2) := PLift.up <| by decide +kernel
private def batch375_11 : PLift (childSlice13 (accepts 10) c375 11 1) := PLift.up <| by decide +kernel
private def batch375_12 : PLift (childSlice13 (accepts 10) c375 12 1) := PLift.up <| by decide +kernel
private def batch375_13 : PLift (childSlice13 (accepts 10) c375 13 1) := PLift.up <| by decide +kernel
private def batch375_14 : PLift (childSlice13 (accepts 10) c375 14 2) := PLift.up <| by decide +kernel
private def closed375 : PLift (accepts 11 n375 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch375_0.down
  apply suffixOfSlice13 batch375_5.down
  apply suffixOfSlice13 batch375_6.down
  apply suffixOfSlice13 batch375_8.down
  apply suffixOfSlice13 batch375_9.down
  apply suffixOfSlice13 batch375_11.down
  apply suffixOfSlice13 batch375_12.down
  apply suffixOfSlice13 batch375_13.down
  apply suffixOfSlice13 batch375_14.down
  exact suffixEnd13 (i := 16) (by decide +kernel)

private def n1875 : KernelNode13 := ⟨[(3,1),(5,4)],1875,3124,0,primeAtlas.drop 1⟩
private abbrev c1875 := children 9 n1875
private def batch1875_0 : PLift (childSlice13 (accepts 10) c1875 0 4) := PLift.up <| by decide +kernel
private def batch1875_4 : PLift (childSlice13 (accepts 10) c1875 4 1) := PLift.up <| by decide +kernel
private def batch1875_5 : PLift (childSlice13 (accepts 10) c1875 5 2) := PLift.up <| by decide +kernel
private def batch1875_7 : PLift (childSlice13 (accepts 10) c1875 7 2) := PLift.up <| by decide +kernel
private def batch1875_9 : PLift (childSlice13 (accepts 10) c1875 9 2) := PLift.up <| by decide +kernel
private def closed1875 : PLift (accepts 11 n1875 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch1875_0.down
  apply suffixOfSlice13 batch1875_4.down
  apply suffixOfSlice13 batch1875_5.down
  apply suffixOfSlice13 batch1875_7.down
  apply suffixOfSlice13 batch1875_9.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def n21 : KernelNode13 := ⟨[(3,1),(7,1)],21,32,0,primeAtlas.drop 2⟩
private abbrev c21 := children 9 n21
private def n231 : KernelNode13 := ⟨[(3,1),(7,1),(11,1)],231,384,0,primeAtlas.drop 3⟩
private abbrev c231 := children 8 n231
private def n3003 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(13,1)],3003,5376,31,primeAtlas.drop 4⟩
private abbrev c3003 := children 7 n3003
private def batch3003_0 : PLift (childSlice13 (accepts 8) c3003 0 12) := PLift.up <| by decide +kernel
private def batch3003_12 : PLift (childSlice13 (accepts 8) c3003 12 11) := PLift.up <| by decide +kernel
private def closed3003 : PLift (accepts 9 n3003 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch3003_0.down
  apply suffixOfSlice13 batch3003_12.down
  exact suffixEnd13 (i := 23) (by decide +kernel)

private def n3927 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1)],3927,6912,68,primeAtlas.drop 5⟩
private abbrev c3927 := children 7 n3927
private def n74613 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(19,1)],74613,138240,68,primeAtlas.drop 6⟩
private abbrev c74613 := children 6 n74613
private def batch74613_0 : PLift (childSlice13 (accepts 7) c74613 0 12) := PLift.up <| by decide +kernel
private def batch74613_12 : PLift (childSlice13 (accepts 7) c74613 12 8) := PLift.up <| by decide +kernel
private def batch74613_20 : PLift (childSlice13 (accepts 7) c74613 20 2) := PLift.up <| by decide +kernel
private def batch74613_22 : PLift (childSlice13 (accepts 7) c74613 22 2) := PLift.up <| by decide +kernel
private def closed74613 : PLift (accepts 8 n74613 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch74613_0.down
  apply suffixOfSlice13 batch74613_12.down
  apply suffixOfSlice13 batch74613_20.down
  apply suffixOfSlice13 batch74613_22.down
  exact suffixEnd13 (i := 24) (by decide +kernel)

private def n90321 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1)],90321,165888,68,primeAtlas.drop 7⟩
private abbrev c90321 := children 6 n90321
private def n3341877 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1),(37,1)],3341877,6303744,68,primeAtlas.drop 10⟩
private abbrev c3341877 := children 5 n3341877
private def batch3341877_0 : PLift (childSlice13 (accepts 6) c3341877 0 12) := PLift.up <| by decide +kernel
private def batch3341877_12 : PLift (childSlice13 (accepts 6) c3341877 12 6) := PLift.up <| by decide +kernel
private def closed3341877 : PLift (accepts 7 n3341877 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch3341877_0.down
  apply suffixOfSlice13 batch3341877_12.down
  exact suffixEnd13 (i := 18) (by decide +kernel)

private def n4245087 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1),(47,1)],4245087,7962624,68,primeAtlas.drop 13⟩
private abbrev c4245087 := children 5 n4245087
private def batch4245087_0 : PLift (childSlice13 (accepts 6) c4245087 0 1) := PLift.up <| by decide +kernel
private def batch4245087_1 : PLift (childSlice13 (accepts 6) c4245087 1 1) := PLift.up <| by decide +kernel
private def batch4245087_2 : PLift (childSlice13 (accepts 6) c4245087 2 2) := PLift.up <| by decide +kernel
private def batch4245087_4 : PLift (childSlice13 (accepts 6) c4245087 4 1) := PLift.up <| by decide +kernel
private def batch4245087_5 : PLift (childSlice13 (accepts 6) c4245087 5 1) := PLift.up <| by decide +kernel
private def batch4245087_6 : PLift (childSlice13 (accepts 6) c4245087 6 4) := PLift.up <| by decide +kernel
private def closed4245087 : PLift (accepts 7 n4245087 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4245087_0.down
  apply suffixOfSlice13 batch4245087_1.down
  apply suffixOfSlice13 batch4245087_2.down
  apply suffixOfSlice13 batch4245087_4.down
  apply suffixOfSlice13 batch4245087_5.down
  apply suffixOfSlice13 batch4245087_6.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n4787013 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1),(53,1)],4787013,8957952,68,primeAtlas.drop 14⟩
private abbrev c4787013 := children 5 n4787013
private def batch4787013_0 : PLift (childSlice13 (accepts 6) c4787013 0 1) := PLift.up <| by decide +kernel
private def batch4787013_1 : PLift (childSlice13 (accepts 6) c4787013 1 2) := PLift.up <| by decide +kernel
private def batch4787013_3 : PLift (childSlice13 (accepts 6) c4787013 3 1) := PLift.up <| by decide +kernel
private def batch4787013_4 : PLift (childSlice13 (accepts 6) c4787013 4 3) := PLift.up <| by decide +kernel
private def batch4787013_7 : PLift (childSlice13 (accepts 6) c4787013 7 1) := PLift.up <| by decide +kernel
private def closed4787013 : PLift (accepts 7 n4787013 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4787013_0.down
  apply suffixOfSlice13 batch4787013_1.down
  apply suffixOfSlice13 batch4787013_3.down
  apply suffixOfSlice13 batch4787013_4.down
  apply suffixOfSlice13 batch4787013_7.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n5328939 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1),(59,1)],5328939,9953280,68,primeAtlas.drop 15⟩
private abbrev c5328939 := children 5 n5328939
private def batch5328939_0 : PLift (childSlice13 (accepts 6) c5328939 0 2) := PLift.up <| by decide +kernel
private def batch5328939_2 : PLift (childSlice13 (accepts 6) c5328939 2 1) := PLift.up <| by decide +kernel
private def batch5328939_3 : PLift (childSlice13 (accepts 6) c5328939 3 3) := PLift.up <| by decide +kernel
private def batch5328939_6 : PLift (childSlice13 (accepts 6) c5328939 6 1) := PLift.up <| by decide +kernel
private def closed5328939 : PLift (accepts 7 n5328939 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5328939_0.down
  apply suffixOfSlice13 batch5328939_2.down
  apply suffixOfSlice13 batch5328939_3.down
  apply suffixOfSlice13 batch5328939_6.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n5509581 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1),(61,1)],5509581,10285056,68,primeAtlas.drop 16⟩
private abbrev c5509581 := children 5 n5509581
private def batch5509581_0 : PLift (childSlice13 (accepts 6) c5509581 0 2) := PLift.up <| by decide +kernel
private def batch5509581_2 : PLift (childSlice13 (accepts 6) c5509581 2 3) := PLift.up <| by decide +kernel
private def closed5509581 : PLift (accepts 7 n5509581 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5509581_0.down
  apply suffixOfSlice13 batch5509581_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch90321_0 : PLift (childSlice13 (accepts 7) c90321 0 5) := PLift.up <| by decide +kernel
private def batch90321_5 : PLift (childSlice13 (accepts 7) c90321 5 1) := PLift.up <| sliceOne13 (x := n3341877) (by decide +kernel) closed3341877.down
private def batch90321_6 : PLift (childSlice13 (accepts 7) c90321 6 5) := PLift.up <| by decide +kernel
private def batch90321_11 : PLift (childSlice13 (accepts 7) c90321 11 1) := PLift.up <| sliceOne13 (x := n4245087) (by decide +kernel) closed4245087.down
private def batch90321_12 : PLift (childSlice13 (accepts 7) c90321 12 1) := PLift.up <| sliceOne13 (x := n4787013) (by decide +kernel) closed4787013.down
private def batch90321_13 : PLift (childSlice13 (accepts 7) c90321 13 1) := PLift.up <| sliceOne13 (x := n5328939) (by decide +kernel) closed5328939.down
private def batch90321_14 : PLift (childSlice13 (accepts 7) c90321 14 1) := PLift.up <| sliceOne13 (x := n5509581) (by decide +kernel) closed5509581.down
private def batch90321_15 : PLift (childSlice13 (accepts 7) c90321 15 2) := PLift.up <| by decide +kernel
private def batch90321_17 : PLift (childSlice13 (accepts 7) c90321 17 1) := PLift.up <| by decide +kernel
private def closed90321 : PLift (accepts 8 n90321 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch90321_0.down
  apply suffixOfSlice13 batch90321_5.down
  apply suffixOfSlice13 batch90321_6.down
  apply suffixOfSlice13 batch90321_11.down
  apply suffixOfSlice13 batch90321_12.down
  apply suffixOfSlice13 batch90321_13.down
  apply suffixOfSlice13 batch90321_14.down
  apply suffixOfSlice13 batch90321_15.down
  apply suffixOfSlice13 batch90321_17.down
  exact suffixEnd13 (i := 18) (by decide +kernel)

private def n113883 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(29,1)],113883,207360,68,primeAtlas.drop 8⟩
private abbrev c113883 := children 6 n113883
private def n3530373 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(29,1),(31,1)],3530373,6635520,68,primeAtlas.drop 9⟩
private abbrev c3530373 := children 5 n3530373
private def batch3530373_0 : PLift (childSlice13 (accepts 6) c3530373 0 10) := PLift.up <| by decide +kernel
private def batch3530373_10 : PLift (childSlice13 (accepts 6) c3530373 10 1) := PLift.up <| by decide +kernel
private def batch3530373_11 : PLift (childSlice13 (accepts 6) c3530373 11 3) := PLift.up <| by decide +kernel
private def batch3530373_14 : PLift (childSlice13 (accepts 6) c3530373 14 1) := PLift.up <| by decide +kernel
private def batch3530373_15 : PLift (childSlice13 (accepts 6) c3530373 15 3) := PLift.up <| by decide +kernel
private def batch3530373_18 : PLift (childSlice13 (accepts 6) c3530373 18 2) := PLift.up <| by decide +kernel
private def closed3530373 : PLift (accepts 7 n3530373 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch3530373_0.down
  apply suffixOfSlice13 batch3530373_10.down
  apply suffixOfSlice13 batch3530373_11.down
  apply suffixOfSlice13 batch3530373_14.down
  apply suffixOfSlice13 batch3530373_15.down
  apply suffixOfSlice13 batch3530373_18.down
  exact suffixEnd13 (i := 20) (by decide +kernel)

private def n4213671 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(29,1),(37,1)],4213671,7879680,68,primeAtlas.drop 10⟩
private abbrev c4213671 := children 5 n4213671
private def n198042537 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(29,1),(37,1),(47,1)],198042537,378224640,68,primeAtlas.drop 13⟩
private abbrev c198042537 := children 4 n198042537
private def batch198042537_0 : PLift (childSlice13 (accepts 5) c198042537 0 12) := PLift.up <| by decide +kernel
private def batch198042537_12 : PLift (childSlice13 (accepts 5) c198042537 12 3) := PLift.up <| by decide +kernel
private def closed198042537 : PLift (accepts 6 n198042537 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch198042537_0.down
  apply suffixOfSlice13 batch198042537_12.down
  exact suffixEnd13 (i := 15) (by decide +kernel)

private def batch4213671_0 : PLift (childSlice13 (accepts 6) c4213671 0 4) := PLift.up <| by decide +kernel
private def batch4213671_4 : PLift (childSlice13 (accepts 6) c4213671 4 1) := PLift.up <| sliceOne13 (x := n198042537) (by decide +kernel) closed198042537.down
private def batch4213671_5 : PLift (childSlice13 (accepts 6) c4213671 5 1) := PLift.up <| by decide +kernel
private def batch4213671_6 : PLift (childSlice13 (accepts 6) c4213671 6 1) := PLift.up <| by decide +kernel
private def batch4213671_7 : PLift (childSlice13 (accepts 6) c4213671 7 1) := PLift.up <| by decide +kernel
private def batch4213671_8 : PLift (childSlice13 (accepts 6) c4213671 8 2) := PLift.up <| by decide +kernel
private def batch4213671_10 : PLift (childSlice13 (accepts 6) c4213671 10 2) := PLift.up <| by decide +kernel
private def batch4213671_12 : PLift (childSlice13 (accepts 6) c4213671 12 3) := PLift.up <| by decide +kernel
private def closed4213671 : PLift (accepts 7 n4213671 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4213671_0.down
  apply suffixOfSlice13 batch4213671_4.down
  apply suffixOfSlice13 batch4213671_5.down
  apply suffixOfSlice13 batch4213671_6.down
  apply suffixOfSlice13 batch4213671_7.down
  apply suffixOfSlice13 batch4213671_8.down
  apply suffixOfSlice13 batch4213671_10.down
  apply suffixOfSlice13 batch4213671_12.down
  exact suffixEnd13 (i := 15) (by decide +kernel)

private def n5352501 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(29,1),(47,1)],5352501,9953280,68,primeAtlas.drop 13⟩
private abbrev c5352501 := children 5 n5352501
private def batch5352501_0 : PLift (childSlice13 (accepts 6) c5352501 0 1) := PLift.up <| by decide +kernel
private def batch5352501_1 : PLift (childSlice13 (accepts 6) c5352501 1 1) := PLift.up <| by decide +kernel
private def batch5352501_2 : PLift (childSlice13 (accepts 6) c5352501 2 2) := PLift.up <| by decide +kernel
private def batch5352501_4 : PLift (childSlice13 (accepts 6) c5352501 4 3) := PLift.up <| by decide +kernel
private def closed5352501 : PLift (accepts 7 n5352501 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5352501_0.down
  apply suffixOfSlice13 batch5352501_1.down
  apply suffixOfSlice13 batch5352501_2.down
  apply suffixOfSlice13 batch5352501_4.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n6035799 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(29,1),(53,1)],6035799,11197440,68,primeAtlas.drop 14⟩
private abbrev c6035799 := children 5 n6035799
private def batch6035799_0 : PLift (childSlice13 (accepts 6) c6035799 0 1) := PLift.up <| by decide +kernel
private def batch6035799_1 : PLift (childSlice13 (accepts 6) c6035799 1 3) := PLift.up <| by decide +kernel
private def batch6035799_4 : PLift (childSlice13 (accepts 6) c6035799 4 2) := PLift.up <| by decide +kernel
private def closed6035799 : PLift (accepts 7 n6035799 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch6035799_0.down
  apply suffixOfSlice13 batch6035799_1.down
  apply suffixOfSlice13 batch6035799_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch113883_0 : PLift (childSlice13 (accepts 7) c113883 0 1) := PLift.up <| sliceOne13 (x := n3530373) (by decide +kernel) closed3530373.down
private def batch113883_1 : PLift (childSlice13 (accepts 7) c113883 1 1) := PLift.up <| by decide +kernel
private def batch113883_2 : PLift (childSlice13 (accepts 7) c113883 2 1) := PLift.up <| sliceOne13 (x := n4213671) (by decide +kernel) closed4213671.down
private def batch113883_3 : PLift (childSlice13 (accepts 7) c113883 3 5) := PLift.up <| by decide +kernel
private def batch113883_8 : PLift (childSlice13 (accepts 7) c113883 8 1) := PLift.up <| sliceOne13 (x := n5352501) (by decide +kernel) closed5352501.down
private def batch113883_9 : PLift (childSlice13 (accepts 7) c113883 9 1) := PLift.up <| sliceOne13 (x := n6035799) (by decide +kernel) closed6035799.down
private def batch113883_10 : PLift (childSlice13 (accepts 7) c113883 10 1) := PLift.up <| by decide +kernel
private def batch113883_11 : PLift (childSlice13 (accepts 7) c113883 11 3) := PLift.up <| by decide +kernel
private def closed113883 : PLift (accepts 8 n113883 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch113883_0.down
  apply suffixOfSlice13 batch113883_1.down
  apply suffixOfSlice13 batch113883_2.down
  apply suffixOfSlice13 batch113883_3.down
  apply suffixOfSlice13 batch113883_8.down
  apply suffixOfSlice13 batch113883_9.down
  apply suffixOfSlice13 batch113883_10.down
  apply suffixOfSlice13 batch113883_11.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def n121737 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(31,1)],121737,221184,68,primeAtlas.drop 9⟩
private abbrev c121737 := children 6 n121737
private def n4504269 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(31,1),(37,1)],4504269,8404992,68,primeAtlas.drop 10⟩
private abbrev c4504269 := children 5 n4504269
private def n211700643 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(31,1),(37,1),(47,1)],211700643,403439616,68,primeAtlas.drop 13⟩
private abbrev c211700643 := children 4 n211700643
private def batch211700643_0 : PLift (childSlice13 (accepts 5) c211700643 0 12) := PLift.up <| by decide +kernel
private def batch211700643_12 : PLift (childSlice13 (accepts 5) c211700643 12 2) := PLift.up <| by decide +kernel
private def closed211700643 : PLift (accepts 6 n211700643 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch211700643_0.down
  apply suffixOfSlice13 batch211700643_12.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def batch4504269_0 : PLift (childSlice13 (accepts 6) c4504269 0 4) := PLift.up <| by decide +kernel
private def batch4504269_4 : PLift (childSlice13 (accepts 6) c4504269 4 1) := PLift.up <| sliceOne13 (x := n211700643) (by decide +kernel) closed211700643.down
private def batch4504269_5 : PLift (childSlice13 (accepts 6) c4504269 5 1) := PLift.up <| by decide +kernel
private def batch4504269_6 : PLift (childSlice13 (accepts 6) c4504269 6 1) := PLift.up <| by decide +kernel
private def batch4504269_7 : PLift (childSlice13 (accepts 6) c4504269 7 2) := PLift.up <| by decide +kernel
private def batch4504269_9 : PLift (childSlice13 (accepts 6) c4504269 9 4) := PLift.up <| by decide +kernel
private def batch4504269_13 : PLift (childSlice13 (accepts 6) c4504269 13 1) := PLift.up <| by decide +kernel
private def closed4504269 : PLift (accepts 7 n4504269 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4504269_0.down
  apply suffixOfSlice13 batch4504269_4.down
  apply suffixOfSlice13 batch4504269_5.down
  apply suffixOfSlice13 batch4504269_6.down
  apply suffixOfSlice13 batch4504269_7.down
  apply suffixOfSlice13 batch4504269_9.down
  apply suffixOfSlice13 batch4504269_13.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def n5721639 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(31,1),(47,1)],5721639,10616832,68,primeAtlas.drop 13⟩
private abbrev c5721639 := children 5 n5721639
private def batch5721639_0 : PLift (childSlice13 (accepts 6) c5721639 0 1) := PLift.up <| by decide +kernel
private def batch5721639_1 : PLift (childSlice13 (accepts 6) c5721639 1 3) := PLift.up <| by decide +kernel
private def batch5721639_4 : PLift (childSlice13 (accepts 6) c5721639 4 3) := PLift.up <| by decide +kernel
private def closed5721639 : PLift (accepts 7 n5721639 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5721639_0.down
  apply suffixOfSlice13 batch5721639_1.down
  apply suffixOfSlice13 batch5721639_4.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def batch121737_0 : PLift (childSlice13 (accepts 7) c121737 0 1) := PLift.up <| sliceOne13 (x := n4504269) (by decide +kernel) closed4504269.down
private def batch121737_1 : PLift (childSlice13 (accepts 7) c121737 1 5) := PLift.up <| by decide +kernel
private def batch121737_6 : PLift (childSlice13 (accepts 7) c121737 6 1) := PLift.up <| sliceOne13 (x := n5721639) (by decide +kernel) closed5721639.down
private def batch121737_7 : PLift (childSlice13 (accepts 7) c121737 7 1) := PLift.up <| by decide +kernel
private def batch121737_8 : PLift (childSlice13 (accepts 7) c121737 8 3) := PLift.up <| by decide +kernel
private def closed121737 : PLift (accepts 8 n121737 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch121737_0.down
  apply suffixOfSlice13 batch121737_1.down
  apply suffixOfSlice13 batch121737_6.down
  apply suffixOfSlice13 batch121737_7.down
  apply suffixOfSlice13 batch121737_8.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def n145299 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(37,1)],145299,262656,68,primeAtlas.drop 10⟩
private abbrev c145299 := children 6 n145299
private def n6829053 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(17,1),(37,1),(47,1)],6829053,12607488,68,primeAtlas.drop 13⟩
private abbrev c6829053 := children 5 n6829053
private def batch6829053_0 : PLift (childSlice13 (accepts 6) c6829053 0 1) := PLift.up <| by decide +kernel
private def batch6829053_1 : PLift (childSlice13 (accepts 6) c6829053 1 3) := PLift.up <| by decide +kernel
private def batch6829053_4 : PLift (childSlice13 (accepts 6) c6829053 4 1) := PLift.up <| by decide +kernel
private def closed6829053 : PLift (accepts 7 n6829053 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch6829053_0.down
  apply suffixOfSlice13 batch6829053_1.down
  apply suffixOfSlice13 batch6829053_4.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch145299_0 : PLift (childSlice13 (accepts 7) c145299 0 4) := PLift.up <| by decide +kernel
private def batch145299_4 : PLift (childSlice13 (accepts 7) c145299 4 1) := PLift.up <| sliceOne13 (x := n6829053) (by decide +kernel) closed6829053.down
private def batch145299_5 : PLift (childSlice13 (accepts 7) c145299 5 1) := PLift.up <| by decide +kernel
private def batch145299_6 : PLift (childSlice13 (accepts 7) c145299 6 2) := PLift.up <| by decide +kernel
private def closed145299 : PLift (accepts 8 n145299 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch145299_0.down
  apply suffixOfSlice13 batch145299_4.down
  apply suffixOfSlice13 batch145299_5.down
  apply suffixOfSlice13 batch145299_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def batch3927_0 : PLift (childSlice13 (accepts 8) c3927 0 1) := PLift.up <| sliceOne13 (x := n74613) (by decide +kernel) closed74613.down
private def batch3927_1 : PLift (childSlice13 (accepts 8) c3927 1 2) := PLift.up <| by decide +kernel
private def batch3927_3 : PLift (childSlice13 (accepts 8) c3927 3 1) := PLift.up <| sliceOne13 (x := n90321) (by decide +kernel) closed90321.down
private def batch3927_4 : PLift (childSlice13 (accepts 8) c3927 4 2) := PLift.up <| by decide +kernel
private def batch3927_6 : PLift (childSlice13 (accepts 8) c3927 6 1) := PLift.up <| sliceOne13 (x := n113883) (by decide +kernel) closed113883.down
private def batch3927_7 : PLift (childSlice13 (accepts 8) c3927 7 1) := PLift.up <| by decide +kernel
private def batch3927_8 : PLift (childSlice13 (accepts 8) c3927 8 1) := PLift.up <| sliceOne13 (x := n121737) (by decide +kernel) closed121737.down
private def batch3927_9 : PLift (childSlice13 (accepts 8) c3927 9 1) := PLift.up <| by decide +kernel
private def batch3927_10 : PLift (childSlice13 (accepts 8) c3927 10 1) := PLift.up <| sliceOne13 (x := n145299) (by decide +kernel) closed145299.down
private def batch3927_11 : PLift (childSlice13 (accepts 8) c3927 11 4) := PLift.up <| by decide +kernel
private def batch3927_15 : PLift (childSlice13 (accepts 8) c3927 15 1) := PLift.up <| by decide +kernel
private def batch3927_16 : PLift (childSlice13 (accepts 8) c3927 16 1) := PLift.up <| by decide +kernel
private def closed3927 : PLift (accepts 9 n3927 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch3927_0.down
  apply suffixOfSlice13 batch3927_1.down
  apply suffixOfSlice13 batch3927_3.down
  apply suffixOfSlice13 batch3927_4.down
  apply suffixOfSlice13 batch3927_6.down
  apply suffixOfSlice13 batch3927_7.down
  apply suffixOfSlice13 batch3927_8.down
  apply suffixOfSlice13 batch3927_9.down
  apply suffixOfSlice13 batch3927_10.down
  apply suffixOfSlice13 batch3927_11.down
  apply suffixOfSlice13 batch3927_15.down
  apply suffixOfSlice13 batch3927_16.down
  exact suffixEnd13 (i := 17) (by decide +kernel)

private def n4389 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1)],4389,7680,50,primeAtlas.drop 6⟩
private abbrev c4389 := children 7 n4389
private def n100947 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1)],100947,184320,50,primeAtlas.drop 7⟩
private abbrev c100947 := children 6 n100947
private def n2927463 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1),(29,1)],2927463,5529600,50,primeAtlas.drop 8⟩
private abbrev c2927463 := children 5 n2927463
private def batch2927463_0 : PLift (childSlice13 (accepts 6) c2927463 0 12) := PLift.up <| by decide +kernel
private def batch2927463_12 : PLift (childSlice13 (accepts 6) c2927463 12 12) := PLift.up <| by decide +kernel
private def closed2927463 : PLift (accepts 7 n2927463 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch2927463_0.down
  apply suffixOfSlice13 batch2927463_12.down
  exact suffixEnd13 (i := 24) (by decide +kernel)

private def n3129357 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1),(31,1)],3129357,5898240,50,primeAtlas.drop 9⟩
private abbrev c3129357 := children 5 n3129357
private def batch3129357_0 : PLift (childSlice13 (accepts 6) c3129357 0 12) := PLift.up <| by decide +kernel
private def batch3129357_12 : PLift (childSlice13 (accepts 6) c3129357 12 5) := PLift.up <| by decide +kernel
private def batch3129357_17 : PLift (childSlice13 (accepts 6) c3129357 17 4) := PLift.up <| by decide +kernel
private def closed3129357 : PLift (accepts 7 n3129357 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch3129357_0.down
  apply suffixOfSlice13 batch3129357_12.down
  apply suffixOfSlice13 batch3129357_17.down
  exact suffixEnd13 (i := 21) (by decide +kernel)

private def n4744509 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1),(47,1)],4744509,8847360,50,primeAtlas.drop 13⟩
private abbrev c4744509 := children 5 n4744509
private def batch4744509_0 : PLift (childSlice13 (accepts 6) c4744509 0 1) := PLift.up <| by decide +kernel
private def batch4744509_1 : PLift (childSlice13 (accepts 6) c4744509 1 1) := PLift.up <| by decide +kernel
private def batch4744509_2 : PLift (childSlice13 (accepts 6) c4744509 2 1) := PLift.up <| by decide +kernel
private def batch4744509_3 : PLift (childSlice13 (accepts 6) c4744509 3 1) := PLift.up <| by decide +kernel
private def batch4744509_4 : PLift (childSlice13 (accepts 6) c4744509 4 2) := PLift.up <| by decide +kernel
private def batch4744509_6 : PLift (childSlice13 (accepts 6) c4744509 6 2) := PLift.up <| by decide +kernel
private def closed4744509 : PLift (accepts 7 n4744509 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4744509_0.down
  apply suffixOfSlice13 batch4744509_1.down
  apply suffixOfSlice13 batch4744509_2.down
  apply suffixOfSlice13 batch4744509_3.down
  apply suffixOfSlice13 batch4744509_4.down
  apply suffixOfSlice13 batch4744509_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n5350191 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1),(53,1)],5350191,9953280,50,primeAtlas.drop 14⟩
private abbrev c5350191 := children 5 n5350191
private def batch5350191_0 : PLift (childSlice13 (accepts 6) c5350191 0 1) := PLift.up <| by decide +kernel
private def batch5350191_1 : PLift (childSlice13 (accepts 6) c5350191 1 1) := PLift.up <| by decide +kernel
private def batch5350191_2 : PLift (childSlice13 (accepts 6) c5350191 2 2) := PLift.up <| by decide +kernel
private def batch5350191_4 : PLift (childSlice13 (accepts 6) c5350191 4 2) := PLift.up <| by decide +kernel
private def closed5350191 : PLift (accepts 7 n5350191 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5350191_0.down
  apply suffixOfSlice13 batch5350191_1.down
  apply suffixOfSlice13 batch5350191_2.down
  apply suffixOfSlice13 batch5350191_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n5955873 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1),(59,1)],5955873,11059200,50,primeAtlas.drop 15⟩
private abbrev c5955873 := children 5 n5955873
private def batch5955873_0 : PLift (childSlice13 (accepts 6) c5955873 0 1) := PLift.up <| by decide +kernel
private def batch5955873_1 : PLift (childSlice13 (accepts 6) c5955873 1 2) := PLift.up <| by decide +kernel
private def batch5955873_3 : PLift (childSlice13 (accepts 6) c5955873 3 2) := PLift.up <| by decide +kernel
private def closed5955873 : PLift (accepts 7 n5955873 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5955873_0.down
  apply suffixOfSlice13 batch5955873_1.down
  apply suffixOfSlice13 batch5955873_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch100947_0 : PLift (childSlice13 (accepts 7) c100947 0 1) := PLift.up <| sliceOne13 (x := n2927463) (by decide +kernel) closed2927463.down
private def batch100947_1 : PLift (childSlice13 (accepts 7) c100947 1 2) := PLift.up <| by decide +kernel
private def batch100947_3 : PLift (childSlice13 (accepts 7) c100947 3 1) := PLift.up <| sliceOne13 (x := n3129357) (by decide +kernel) closed3129357.down
private def batch100947_4 : PLift (childSlice13 (accepts 7) c100947 4 7) := PLift.up <| by decide +kernel
private def batch100947_11 : PLift (childSlice13 (accepts 7) c100947 11 1) := PLift.up <| sliceOne13 (x := n4744509) (by decide +kernel) closed4744509.down
private def batch100947_12 : PLift (childSlice13 (accepts 7) c100947 12 1) := PLift.up <| sliceOne13 (x := n5350191) (by decide +kernel) closed5350191.down
private def batch100947_13 : PLift (childSlice13 (accepts 7) c100947 13 1) := PLift.up <| sliceOne13 (x := n5955873) (by decide +kernel) closed5955873.down
private def batch100947_14 : PLift (childSlice13 (accepts 7) c100947 14 1) := PLift.up <| by decide +kernel
private def batch100947_15 : PLift (childSlice13 (accepts 7) c100947 15 2) := PLift.up <| by decide +kernel
private def closed100947 : PLift (accepts 8 n100947 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch100947_0.down
  apply suffixOfSlice13 batch100947_1.down
  apply suffixOfSlice13 batch100947_3.down
  apply suffixOfSlice13 batch100947_4.down
  apply suffixOfSlice13 batch100947_11.down
  apply suffixOfSlice13 batch100947_12.down
  apply suffixOfSlice13 batch100947_13.down
  apply suffixOfSlice13 batch100947_14.down
  apply suffixOfSlice13 batch100947_15.down
  exact suffixEnd13 (i := 17) (by decide +kernel)

private def n127281 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(29,1)],127281,230400,50,primeAtlas.drop 8⟩
private abbrev c127281 := children 6 n127281
private def n3945711 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(29,1),(31,1)],3945711,7372800,50,primeAtlas.drop 9⟩
private abbrev c3945711 := children 5 n3945711
private def n185448417 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(29,1),(31,1),(47,1)],185448417,353894400,50,primeAtlas.drop 13⟩
private abbrev c185448417 := children 4 n185448417
private def batch185448417_0 : PLift (childSlice13 (accepts 5) c185448417 0 12) := PLift.up <| by decide +kernel
private def batch185448417_12 : PLift (childSlice13 (accepts 5) c185448417 12 3) := PLift.up <| by decide +kernel
private def closed185448417 : PLift (accepts 6 n185448417 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch185448417_0.down
  apply suffixOfSlice13 batch185448417_12.down
  exact suffixEnd13 (i := 15) (by decide +kernel)

private def batch3945711_0 : PLift (childSlice13 (accepts 6) c3945711 0 6) := PLift.up <| by decide +kernel
private def batch3945711_6 : PLift (childSlice13 (accepts 6) c3945711 6 1) := PLift.up <| sliceOne13 (x := n185448417) (by decide +kernel) closed185448417.down
private def batch3945711_7 : PLift (childSlice13 (accepts 6) c3945711 7 1) := PLift.up <| by decide +kernel
private def batch3945711_8 : PLift (childSlice13 (accepts 6) c3945711 8 1) := PLift.up <| by decide +kernel
private def batch3945711_9 : PLift (childSlice13 (accepts 6) c3945711 9 2) := PLift.up <| by decide +kernel
private def batch3945711_11 : PLift (childSlice13 (accepts 6) c3945711 11 1) := PLift.up <| by decide +kernel
private def batch3945711_12 : PLift (childSlice13 (accepts 6) c3945711 12 1) := PLift.up <| by decide +kernel
private def batch3945711_13 : PLift (childSlice13 (accepts 6) c3945711 13 3) := PLift.up <| by decide +kernel
private def batch3945711_16 : PLift (childSlice13 (accepts 6) c3945711 16 1) := PLift.up <| by decide +kernel
private def closed3945711 : PLift (accepts 7 n3945711 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch3945711_0.down
  apply suffixOfSlice13 batch3945711_6.down
  apply suffixOfSlice13 batch3945711_7.down
  apply suffixOfSlice13 batch3945711_8.down
  apply suffixOfSlice13 batch3945711_9.down
  apply suffixOfSlice13 batch3945711_11.down
  apply suffixOfSlice13 batch3945711_12.down
  apply suffixOfSlice13 batch3945711_13.down
  apply suffixOfSlice13 batch3945711_16.down
  exact suffixEnd13 (i := 17) (by decide +kernel)

private def n5982207 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(29,1),(47,1)],5982207,11059200,50,primeAtlas.drop 13⟩
private abbrev c5982207 := children 5 n5982207
private def batch5982207_0 : PLift (childSlice13 (accepts 6) c5982207 0 1) := PLift.up <| by decide +kernel
private def batch5982207_1 : PLift (childSlice13 (accepts 6) c5982207 1 1) := PLift.up <| by decide +kernel
private def batch5982207_2 : PLift (childSlice13 (accepts 6) c5982207 2 2) := PLift.up <| by decide +kernel
private def batch5982207_4 : PLift (childSlice13 (accepts 6) c5982207 4 2) := PLift.up <| by decide +kernel
private def closed5982207 : PLift (accepts 7 n5982207 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5982207_0.down
  apply suffixOfSlice13 batch5982207_1.down
  apply suffixOfSlice13 batch5982207_2.down
  apply suffixOfSlice13 batch5982207_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n6745893 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(29,1),(53,1)],6745893,12441600,50,primeAtlas.drop 14⟩
private abbrev c6745893 := children 5 n6745893
private def batch6745893_0 : PLift (childSlice13 (accepts 6) c6745893 0 2) := PLift.up <| by decide +kernel
private def batch6745893_2 : PLift (childSlice13 (accepts 6) c6745893 2 2) := PLift.up <| by decide +kernel
private def closed6745893 : PLift (accepts 7 n6745893 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch6745893_0.down
  apply suffixOfSlice13 batch6745893_2.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch127281_0 : PLift (childSlice13 (accepts 7) c127281 0 1) := PLift.up <| sliceOne13 (x := n3945711) (by decide +kernel) closed3945711.down
private def batch127281_1 : PLift (childSlice13 (accepts 7) c127281 1 7) := PLift.up <| by decide +kernel
private def batch127281_8 : PLift (childSlice13 (accepts 7) c127281 8 1) := PLift.up <| sliceOne13 (x := n5982207) (by decide +kernel) closed5982207.down
private def batch127281_9 : PLift (childSlice13 (accepts 7) c127281 9 1) := PLift.up <| sliceOne13 (x := n6745893) (by decide +kernel) closed6745893.down
private def batch127281_10 : PLift (childSlice13 (accepts 7) c127281 10 1) := PLift.up <| by decide +kernel
private def batch127281_11 : PLift (childSlice13 (accepts 7) c127281 11 1) := PLift.up <| by decide +kernel
private def closed127281 : PLift (accepts 8 n127281 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch127281_0.down
  apply suffixOfSlice13 batch127281_1.down
  apply suffixOfSlice13 batch127281_8.down
  apply suffixOfSlice13 batch127281_9.down
  apply suffixOfSlice13 batch127281_10.down
  apply suffixOfSlice13 batch127281_11.down
  exact suffixEnd13 (i := 12) (by decide +kernel)

private def n136059 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(31,1)],136059,245760,50,primeAtlas.drop 9⟩
private abbrev c136059 := children 6 n136059
private def n6394773 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(19,1),(31,1),(47,1)],6394773,11796480,50,primeAtlas.drop 13⟩
private abbrev c6394773 := children 5 n6394773
private def batch6394773_0 : PLift (childSlice13 (accepts 6) c6394773 0 1) := PLift.up <| by decide +kernel
private def batch6394773_1 : PLift (childSlice13 (accepts 6) c6394773 1 3) := PLift.up <| by decide +kernel
private def batch6394773_4 : PLift (childSlice13 (accepts 6) c6394773 4 1) := PLift.up <| by decide +kernel
private def closed6394773 : PLift (accepts 7 n6394773 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch6394773_0.down
  apply suffixOfSlice13 batch6394773_1.down
  apply suffixOfSlice13 batch6394773_4.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch136059_0 : PLift (childSlice13 (accepts 7) c136059 0 6) := PLift.up <| by decide +kernel
private def batch136059_6 : PLift (childSlice13 (accepts 7) c136059 6 1) := PLift.up <| sliceOne13 (x := n6394773) (by decide +kernel) closed6394773.down
private def batch136059_7 : PLift (childSlice13 (accepts 7) c136059 7 1) := PLift.up <| by decide +kernel
private def batch136059_8 : PLift (childSlice13 (accepts 7) c136059 8 2) := PLift.up <| by decide +kernel
private def closed136059 : PLift (accepts 8 n136059 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch136059_0.down
  apply suffixOfSlice13 batch136059_6.down
  apply suffixOfSlice13 batch136059_7.down
  apply suffixOfSlice13 batch136059_8.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def batch4389_0 : PLift (childSlice13 (accepts 8) c4389 0 1) := PLift.up <| sliceOne13 (x := n100947) (by decide +kernel) closed100947.down
private def batch4389_1 : PLift (childSlice13 (accepts 8) c4389 1 2) := PLift.up <| by decide +kernel
private def batch4389_3 : PLift (childSlice13 (accepts 8) c4389 3 1) := PLift.up <| sliceOne13 (x := n127281) (by decide +kernel) closed127281.down
private def batch4389_4 : PLift (childSlice13 (accepts 8) c4389 4 1) := PLift.up <| by decide +kernel
private def batch4389_5 : PLift (childSlice13 (accepts 8) c4389 5 1) := PLift.up <| sliceOne13 (x := n136059) (by decide +kernel) closed136059.down
private def batch4389_6 : PLift (childSlice13 (accepts 8) c4389 6 6) := PLift.up <| by decide +kernel
private def batch4389_12 : PLift (childSlice13 (accepts 8) c4389 12 1) := PLift.up <| by decide +kernel
private def closed4389 : PLift (accepts 9 n4389 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch4389_0.down
  apply suffixOfSlice13 batch4389_1.down
  apply suffixOfSlice13 batch4389_3.down
  apply suffixOfSlice13 batch4389_4.down
  apply suffixOfSlice13 batch4389_5.down
  apply suffixOfSlice13 batch4389_6.down
  apply suffixOfSlice13 batch4389_12.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def n5313 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(23,1)],5313,9216,248,primeAtlas.drop 7⟩
private abbrev c5313 := children 7 n5313
private def n154077 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(23,1),(29,1)],154077,276480,83,primeAtlas.drop 8⟩
private abbrev c154077 := children 6 n154077
private def n4776387 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(23,1),(29,1),(31,1)],4776387,8847360,83,primeAtlas.drop 9⟩
private abbrev c4776387 := children 5 n4776387
private def n176726319 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(23,1),(29,1),(31,1),(37,1)],176726319,336199680,83,primeAtlas.drop 10⟩
private abbrev c176726319 := children 4 n176726319
private def batch176726319_0 : PLift (childSlice13 (accepts 5) c176726319 0 12) := PLift.up <| by decide +kernel
private def batch176726319_12 : PLift (childSlice13 (accepts 5) c176726319 12 8) := PLift.up <| by decide +kernel
private def closed176726319 : PLift (accepts 6 n176726319 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch176726319_0.down
  apply suffixOfSlice13 batch176726319_12.down
  exact suffixEnd13 (i := 20) (by decide +kernel)

private def batch4776387_0 : PLift (childSlice13 (accepts 6) c4776387 0 1) := PLift.up <| sliceOne13 (x := n176726319) (by decide +kernel) closed176726319.down
private def batch4776387_1 : PLift (childSlice13 (accepts 6) c4776387 1 5) := PLift.up <| by decide +kernel
private def batch4776387_6 : PLift (childSlice13 (accepts 6) c4776387 6 1) := PLift.up <| by decide +kernel
private def batch4776387_7 : PLift (childSlice13 (accepts 6) c4776387 7 2) := PLift.up <| by decide +kernel
private def batch4776387_9 : PLift (childSlice13 (accepts 6) c4776387 9 2) := PLift.up <| by decide +kernel
private def batch4776387_11 : PLift (childSlice13 (accepts 6) c4776387 11 3) := PLift.up <| by decide +kernel
private def closed4776387 : PLift (accepts 7 n4776387 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4776387_0.down
  apply suffixOfSlice13 batch4776387_1.down
  apply suffixOfSlice13 batch4776387_6.down
  apply suffixOfSlice13 batch4776387_7.down
  apply suffixOfSlice13 batch4776387_9.down
  apply suffixOfSlice13 batch4776387_11.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def n5700849 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(23,1),(29,1),(37,1)],5700849,10506240,83,primeAtlas.drop 10⟩
private abbrev c5700849 := children 5 n5700849
private def batch5700849_0 : PLift (childSlice13 (accepts 6) c5700849 0 4) := PLift.up <| by decide +kernel
private def batch5700849_4 : PLift (childSlice13 (accepts 6) c5700849 4 2) := PLift.up <| by decide +kernel
private def batch5700849_6 : PLift (childSlice13 (accepts 6) c5700849 6 1) := PLift.up <| by decide +kernel
private def batch5700849_7 : PLift (childSlice13 (accepts 6) c5700849 7 2) := PLift.up <| by decide +kernel
private def batch5700849_9 : PLift (childSlice13 (accepts 6) c5700849 9 2) := PLift.up <| by decide +kernel
private def closed5700849 : PLift (accepts 7 n5700849 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5700849_0.down
  apply suffixOfSlice13 batch5700849_4.down
  apply suffixOfSlice13 batch5700849_6.down
  apply suffixOfSlice13 batch5700849_7.down
  apply suffixOfSlice13 batch5700849_9.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def batch154077_0 : PLift (childSlice13 (accepts 7) c154077 0 1) := PLift.up <| sliceOne13 (x := n4776387) (by decide +kernel) closed4776387.down
private def batch154077_1 : PLift (childSlice13 (accepts 7) c154077 1 1) := PLift.up <| by decide +kernel
private def batch154077_2 : PLift (childSlice13 (accepts 7) c154077 2 1) := PLift.up <| sliceOne13 (x := n5700849) (by decide +kernel) closed5700849.down
private def batch154077_3 : PLift (childSlice13 (accepts 7) c154077 3 5) := PLift.up <| by decide +kernel
private def batch154077_8 : PLift (childSlice13 (accepts 7) c154077 8 1) := PLift.up <| by decide +kernel
private def batch154077_9 : PLift (childSlice13 (accepts 7) c154077 9 2) := PLift.up <| by decide +kernel
private def closed154077 : PLift (accepts 8 n154077 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch154077_0.down
  apply suffixOfSlice13 batch154077_1.down
  apply suffixOfSlice13 batch154077_2.down
  apply suffixOfSlice13 batch154077_3.down
  apply suffixOfSlice13 batch154077_8.down
  apply suffixOfSlice13 batch154077_9.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def n164703 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(23,1),(31,1)],164703,294912,21,primeAtlas.drop 9⟩
private abbrev c164703 := children 6 n164703
private def n6094011 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(23,1),(31,1),(37,1)],6094011,11206656,21,primeAtlas.drop 10⟩
private abbrev c6094011 := children 5 n6094011
private def batch6094011_0 : PLift (childSlice13 (accepts 6) c6094011 0 5) := PLift.up <| by decide +kernel
private def batch6094011_5 : PLift (childSlice13 (accepts 6) c6094011 5 2) := PLift.up <| by decide +kernel
private def batch6094011_7 : PLift (childSlice13 (accepts 6) c6094011 7 4) := PLift.up <| by decide +kernel
private def closed6094011 : PLift (accepts 7 n6094011 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch6094011_0.down
  apply suffixOfSlice13 batch6094011_5.down
  apply suffixOfSlice13 batch6094011_7.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def batch164703_0 : PLift (childSlice13 (accepts 7) c164703 0 1) := PLift.up <| sliceOne13 (x := n6094011) (by decide +kernel) closed6094011.down
private def batch164703_1 : PLift (childSlice13 (accepts 7) c164703 1 5) := PLift.up <| by decide +kernel
private def batch164703_6 : PLift (childSlice13 (accepts 7) c164703 6 1) := PLift.up <| by decide +kernel
private def batch164703_7 : PLift (childSlice13 (accepts 7) c164703 7 2) := PLift.up <| by decide +kernel
private def closed164703 : PLift (accepts 8 n164703 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch164703_0.down
  apply suffixOfSlice13 batch164703_1.down
  apply suffixOfSlice13 batch164703_6.down
  apply suffixOfSlice13 batch164703_7.down
  exact suffixEnd13 (i := 9) (by decide +kernel)

private def batch5313_0 : PLift (childSlice13 (accepts 8) c5313 0 1) := PLift.up <| sliceOne13 (x := n154077) (by decide +kernel) closed154077.down
private def batch5313_1 : PLift (childSlice13 (accepts 8) c5313 1 1) := PLift.up <| by decide +kernel
private def batch5313_2 : PLift (childSlice13 (accepts 8) c5313 2 1) := PLift.up <| sliceOne13 (x := n164703) (by decide +kernel) closed164703.down
private def batch5313_3 : PLift (childSlice13 (accepts 8) c5313 3 1) := PLift.up <| by decide +kernel
private def batch5313_4 : PLift (childSlice13 (accepts 8) c5313 4 1) := PLift.up <| by decide +kernel
private def batch5313_5 : PLift (childSlice13 (accepts 8) c5313 5 3) := PLift.up <| by decide +kernel
private def closed5313 : PLift (accepts 9 n5313 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch5313_0.down
  apply suffixOfSlice13 batch5313_1.down
  apply suffixOfSlice13 batch5313_2.down
  apply suffixOfSlice13 batch5313_3.down
  apply suffixOfSlice13 batch5313_4.down
  apply suffixOfSlice13 batch5313_5.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n6699 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(29,1)],6699,11520,0,primeAtlas.drop 8⟩
private abbrev c6699 := children 7 n6699
private def n207669 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(29,1),(31,1)],207669,368640,28,primeAtlas.drop 9⟩
private abbrev c207669 := children 6 n207669
private def n7683753 : KernelNode13 := ⟨[(3,1),(7,1),(11,1),(29,1),(31,1),(37,1)],7683753,14008320,28,primeAtlas.drop 10⟩
private abbrev c7683753 := children 5 n7683753
private def batch7683753_0 : PLift (childSlice13 (accepts 6) c7683753 0 5) := PLift.up <| by decide +kernel
private def batch7683753_5 : PLift (childSlice13 (accepts 6) c7683753 5 3) := PLift.up <| by decide +kernel
private def closed7683753 : PLift (accepts 7 n7683753 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch7683753_0.down
  apply suffixOfSlice13 batch7683753_5.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def batch207669_0 : PLift (childSlice13 (accepts 7) c207669 0 1) := PLift.up <| sliceOne13 (x := n7683753) (by decide +kernel) closed7683753.down
private def batch207669_1 : PLift (childSlice13 (accepts 7) c207669 1 5) := PLift.up <| by decide +kernel
private def batch207669_6 : PLift (childSlice13 (accepts 7) c207669 6 1) := PLift.up <| by decide +kernel
private def closed207669 : PLift (accepts 8 n207669 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch207669_0.down
  apply suffixOfSlice13 batch207669_1.down
  apply suffixOfSlice13 batch207669_6.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def batch6699_0 : PLift (childSlice13 (accepts 8) c6699 0 1) := PLift.up <| sliceOne13 (x := n207669) (by decide +kernel) closed207669.down
private def batch6699_1 : PLift (childSlice13 (accepts 8) c6699 1 5) := PLift.up <| by decide +kernel
private def closed6699 : PLift (accepts 9 n6699 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch6699_0.down
  apply suffixOfSlice13 batch6699_1.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch231_0 : PLift (childSlice13 (accepts 9) c231 0 1) := PLift.up <| sliceOne13 (x := n3003) (by decide +kernel) closed3003.down
private def batch231_1 : PLift (childSlice13 (accepts 9) c231 1 3) := PLift.up <| by decide +kernel
private def batch231_4 : PLift (childSlice13 (accepts 9) c231 4 1) := PLift.up <| sliceOne13 (x := n3927) (by decide +kernel) closed3927.down
private def batch231_5 : PLift (childSlice13 (accepts 9) c231 5 2) := PLift.up <| by decide +kernel
private def batch231_7 : PLift (childSlice13 (accepts 9) c231 7 1) := PLift.up <| sliceOne13 (x := n4389) (by decide +kernel) closed4389.down
private def batch231_8 : PLift (childSlice13 (accepts 9) c231 8 2) := PLift.up <| by decide +kernel
private def batch231_10 : PLift (childSlice13 (accepts 9) c231 10 1) := PLift.up <| sliceOne13 (x := n5313) (by decide +kernel) closed5313.down
private def batch231_11 : PLift (childSlice13 (accepts 9) c231 11 1) := PLift.up <| by decide +kernel
private def batch231_12 : PLift (childSlice13 (accepts 9) c231 12 1) := PLift.up <| sliceOne13 (x := n6699) (by decide +kernel) closed6699.down
private def batch231_13 : PLift (childSlice13 (accepts 9) c231 13 1) := PLift.up <| by decide +kernel
private def batch231_14 : PLift (childSlice13 (accepts 9) c231 14 1) := PLift.up <| by decide +kernel
private def batch231_15 : PLift (childSlice13 (accepts 9) c231 15 2) := PLift.up <| by decide +kernel
private def closed231 : PLift (accepts 10 n231 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch231_0.down
  apply suffixOfSlice13 batch231_1.down
  apply suffixOfSlice13 batch231_4.down
  apply suffixOfSlice13 batch231_5.down
  apply suffixOfSlice13 batch231_7.down
  apply suffixOfSlice13 batch231_8.down
  apply suffixOfSlice13 batch231_10.down
  apply suffixOfSlice13 batch231_11.down
  apply suffixOfSlice13 batch231_12.down
  apply suffixOfSlice13 batch231_13.down
  apply suffixOfSlice13 batch231_14.down
  apply suffixOfSlice13 batch231_15.down
  exact suffixEnd13 (i := 17) (by decide +kernel)

private def n2541 : KernelNode13 := ⟨[(3,1),(7,1),(11,2)],2541,4256,0,primeAtlas.drop 3⟩
private abbrev c2541 := children 8 n2541
private def batch2541_0 : PLift (childSlice13 (accepts 9) c2541 0 10) := PLift.up <| by decide +kernel
private def batch2541_10 : PLift (childSlice13 (accepts 9) c2541 10 3) := PLift.up <| by decide +kernel
private def closed2541 : PLift (accepts 10 n2541 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch2541_0.down
  apply suffixOfSlice13 batch2541_10.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def n273 : KernelNode13 := ⟨[(3,1),(7,1),(13,1)],273,448,0,primeAtlas.drop 4⟩
private abbrev c273 := children 8 n273
private def batch273_0 : PLift (childSlice13 (accepts 9) c273 0 6) := PLift.up <| by decide +kernel
private def batch273_6 : PLift (childSlice13 (accepts 9) c273 6 2) := PLift.up <| by decide +kernel
private def batch273_8 : PLift (childSlice13 (accepts 9) c273 8 3) := PLift.up <| by decide +kernel
private def batch273_11 : PLift (childSlice13 (accepts 9) c273 11 1) := PLift.up <| by decide +kernel
private def closed273 : PLift (accepts 10 n273 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch273_0.down
  apply suffixOfSlice13 batch273_6.down
  apply suffixOfSlice13 batch273_8.down
  apply suffixOfSlice13 batch273_11.down
  exact suffixEnd13 (i := 12) (by decide +kernel)

private def n3549 : KernelNode13 := ⟨[(3,1),(7,1),(13,2)],3549,5856,0,primeAtlas.drop 4⟩
private abbrev c3549 := children 8 n3549
private def n81627 : KernelNode13 := ⟨[(3,1),(7,1),(13,2),(23,1)],81627,140544,250,primeAtlas.drop 7⟩
private abbrev c81627 := children 7 n81627
private def batch81627_0 : PLift (childSlice13 (accepts 8) c81627 0 1) := PLift.up <| by decide +kernel
private def batch81627_1 : PLift (childSlice13 (accepts 8) c81627 1 1) := PLift.up <| by decide +kernel
private def batch81627_2 : PLift (childSlice13 (accepts 8) c81627 2 3) := PLift.up <| by decide +kernel
private def closed81627 : PLift (accepts 9 n81627 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch81627_0.down
  apply suffixOfSlice13 batch81627_1.down
  apply suffixOfSlice13 batch81627_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch3549_0 : PLift (childSlice13 (accepts 9) c3549 0 2) := PLift.up <| by decide +kernel
private def batch3549_2 : PLift (childSlice13 (accepts 9) c3549 2 2) := PLift.up <| by decide +kernel
private def batch3549_4 : PLift (childSlice13 (accepts 9) c3549 4 1) := PLift.up <| sliceOne13 (x := n81627) (by decide +kernel) closed81627.down
private def batch3549_5 : PLift (childSlice13 (accepts 9) c3549 5 1) := PLift.up <| by decide +kernel
private def batch3549_6 : PLift (childSlice13 (accepts 9) c3549 6 1) := PLift.up <| by decide +kernel
private def batch3549_7 : PLift (childSlice13 (accepts 9) c3549 7 2) := PLift.up <| by decide +kernel
private def closed3549 : PLift (accepts 10 n3549 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch3549_0.down
  apply suffixOfSlice13 batch3549_2.down
  apply suffixOfSlice13 batch3549_4.down
  apply suffixOfSlice13 batch3549_5.down
  apply suffixOfSlice13 batch3549_6.down
  apply suffixOfSlice13 batch3549_7.down
  exact suffixEnd13 (i := 9) (by decide +kernel)

private def n357 : KernelNode13 := ⟨[(3,1),(7,1),(17,1)],357,576,0,primeAtlas.drop 5⟩
private abbrev c357 := children 8 n357
private def n6783 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(19,1)],6783,11520,0,primeAtlas.drop 6⟩
private abbrev c6783 := children 7 n6783
private def n156009 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(19,1),(23,1)],156009,276480,57,primeAtlas.drop 7⟩
private abbrev c156009 := children 6 n156009
private def n4524261 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(19,1),(23,1),(29,1)],4524261,8294400,57,primeAtlas.drop 8⟩
private abbrev c4524261 := children 5 n4524261
private def n140252091 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(19,1),(23,1),(29,1),(31,1)],140252091,265420800,57,primeAtlas.drop 9⟩
private abbrev c140252091 := children 4 n140252091
private def batch140252091_0 : PLift (childSlice13 (accepts 5) c140252091 0 12) := PLift.up <| by decide +kernel
private def batch140252091_12 : PLift (childSlice13 (accepts 5) c140252091 12 8) := PLift.up <| by decide +kernel
private def closed140252091 : PLift (accepts 6 n140252091 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch140252091_0.down
  apply suffixOfSlice13 batch140252091_12.down
  exact suffixEnd13 (i := 20) (by decide +kernel)

private def batch4524261_0 : PLift (childSlice13 (accepts 6) c4524261 0 1) := PLift.up <| sliceOne13 (x := n140252091) (by decide +kernel) closed140252091.down
private def batch4524261_1 : PLift (childSlice13 (accepts 6) c4524261 1 5) := PLift.up <| by decide +kernel
private def batch4524261_6 : PLift (childSlice13 (accepts 6) c4524261 6 2) := PLift.up <| by decide +kernel
private def batch4524261_8 : PLift (childSlice13 (accepts 6) c4524261 8 2) := PLift.up <| by decide +kernel
private def batch4524261_10 : PLift (childSlice13 (accepts 6) c4524261 10 2) := PLift.up <| by decide +kernel
private def batch4524261_12 : PLift (childSlice13 (accepts 6) c4524261 12 2) := PLift.up <| by decide +kernel
private def closed4524261 : PLift (accepts 7 n4524261 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4524261_0.down
  apply suffixOfSlice13 batch4524261_1.down
  apply suffixOfSlice13 batch4524261_6.down
  apply suffixOfSlice13 batch4524261_8.down
  apply suffixOfSlice13 batch4524261_10.down
  apply suffixOfSlice13 batch4524261_12.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def n4836279 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(19,1),(23,1),(31,1)],4836279,8847360,57,primeAtlas.drop 9⟩
private abbrev c4836279 := children 5 n4836279
private def batch4836279_0 : PLift (childSlice13 (accepts 6) c4836279 0 4) := PLift.up <| by decide +kernel
private def batch4836279_4 : PLift (childSlice13 (accepts 6) c4836279 4 2) := PLift.up <| by decide +kernel
private def batch4836279_6 : PLift (childSlice13 (accepts 6) c4836279 6 2) := PLift.up <| by decide +kernel
private def batch4836279_8 : PLift (childSlice13 (accepts 6) c4836279 8 4) := PLift.up <| by decide +kernel
private def closed4836279 : PLift (accepts 7 n4836279 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4836279_0.down
  apply suffixOfSlice13 batch4836279_4.down
  apply suffixOfSlice13 batch4836279_6.down
  apply suffixOfSlice13 batch4836279_8.down
  exact suffixEnd13 (i := 12) (by decide +kernel)

private def batch156009_0 : PLift (childSlice13 (accepts 7) c156009 0 1) := PLift.up <| sliceOne13 (x := n4524261) (by decide +kernel) closed4524261.down
private def batch156009_1 : PLift (childSlice13 (accepts 7) c156009 1 1) := PLift.up <| by decide +kernel
private def batch156009_2 : PLift (childSlice13 (accepts 7) c156009 2 1) := PLift.up <| sliceOne13 (x := n4836279) (by decide +kernel) closed4836279.down
private def batch156009_3 : PLift (childSlice13 (accepts 7) c156009 3 5) := PLift.up <| by decide +kernel
private def batch156009_8 : PLift (childSlice13 (accepts 7) c156009 8 1) := PLift.up <| by decide +kernel
private def batch156009_9 : PLift (childSlice13 (accepts 7) c156009 9 2) := PLift.up <| by decide +kernel
private def closed156009 : PLift (accepts 8 n156009 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch156009_0.down
  apply suffixOfSlice13 batch156009_1.down
  apply suffixOfSlice13 batch156009_2.down
  apply suffixOfSlice13 batch156009_3.down
  apply suffixOfSlice13 batch156009_8.down
  apply suffixOfSlice13 batch156009_9.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def n196707 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(19,1),(29,1)],196707,345600,64,primeAtlas.drop 8⟩
private abbrev c196707 := children 6 n196707
private def n6097917 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(19,1),(29,1),(31,1)],6097917,11059200,64,primeAtlas.drop 9⟩
private abbrev c6097917 := children 5 n6097917
private def batch6097917_0 : PLift (childSlice13 (accepts 6) c6097917 0 5) := PLift.up <| by decide +kernel
private def batch6097917_5 : PLift (childSlice13 (accepts 6) c6097917 5 4) := PLift.up <| by decide +kernel
private def batch6097917_9 : PLift (childSlice13 (accepts 6) c6097917 9 1) := PLift.up <| by decide +kernel
private def closed6097917 : PLift (accepts 7 n6097917 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch6097917_0.down
  apply suffixOfSlice13 batch6097917_5.down
  apply suffixOfSlice13 batch6097917_9.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def batch196707_0 : PLift (childSlice13 (accepts 7) c196707 0 1) := PLift.up <| sliceOne13 (x := n6097917) (by decide +kernel) closed6097917.down
private def batch196707_1 : PLift (childSlice13 (accepts 7) c196707 1 7) := PLift.up <| by decide +kernel
private def closed196707 : PLift (accepts 8 n196707 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch196707_0.down
  apply suffixOfSlice13 batch196707_1.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def batch6783_0 : PLift (childSlice13 (accepts 8) c6783 0 1) := PLift.up <| sliceOne13 (x := n156009) (by decide +kernel) closed156009.down
private def batch6783_1 : PLift (childSlice13 (accepts 8) c6783 1 2) := PLift.up <| by decide +kernel
private def batch6783_3 : PLift (childSlice13 (accepts 8) c6783 3 1) := PLift.up <| sliceOne13 (x := n196707) (by decide +kernel) closed196707.down
private def batch6783_4 : PLift (childSlice13 (accepts 8) c6783 4 1) := PLift.up <| by decide +kernel
private def batch6783_5 : PLift (childSlice13 (accepts 8) c6783 5 1) := PLift.up <| by decide +kernel
private def batch6783_6 : PLift (childSlice13 (accepts 8) c6783 6 4) := PLift.up <| by decide +kernel
private def closed6783 : PLift (accepts 9 n6783 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch6783_0.down
  apply suffixOfSlice13 batch6783_1.down
  apply suffixOfSlice13 batch6783_3.down
  apply suffixOfSlice13 batch6783_4.down
  apply suffixOfSlice13 batch6783_5.down
  apply suffixOfSlice13 batch6783_6.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n128877 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(19,2)],128877,219456,0,primeAtlas.drop 6⟩
private abbrev c128877 := children 7 n128877
private def batch128877_0 : PLift (childSlice13 (accepts 8) c128877 0 2) := PLift.up <| by decide +kernel
private def batch128877_2 : PLift (childSlice13 (accepts 8) c128877 2 1) := PLift.up <| by decide +kernel
private def batch128877_3 : PLift (childSlice13 (accepts 8) c128877 3 3) := PLift.up <| by decide +kernel
private def closed128877 : PLift (accepts 9 n128877 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch128877_0.down
  apply suffixOfSlice13 batch128877_2.down
  apply suffixOfSlice13 batch128877_3.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n8211 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(23,1)],8211,13824,0,primeAtlas.drop 7⟩
private abbrev c8211 := children 7 n8211
private def n238119 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(23,1),(29,1)],238119,414720,67,primeAtlas.drop 8⟩
private abbrev c238119 := children 6 n238119
private def n7381689 : KernelNode13 := ⟨[(3,1),(7,1),(17,1),(23,1),(29,1),(31,1)],7381689,13271040,67,primeAtlas.drop 9⟩
private abbrev c7381689 := children 5 n7381689
private def batch7381689_0 : PLift (childSlice13 (accepts 6) c7381689 0 2) := PLift.up <| by decide +kernel
private def batch7381689_2 : PLift (childSlice13 (accepts 6) c7381689 2 5) := PLift.up <| by decide +kernel
private def batch7381689_7 : PLift (childSlice13 (accepts 6) c7381689 7 1) := PLift.up <| by decide +kernel
private def closed7381689 : PLift (accepts 7 n7381689 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch7381689_0.down
  apply suffixOfSlice13 batch7381689_2.down
  apply suffixOfSlice13 batch7381689_7.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def batch238119_0 : PLift (childSlice13 (accepts 7) c238119 0 1) := PLift.up <| sliceOne13 (x := n7381689) (by decide +kernel) closed7381689.down
private def batch238119_1 : PLift (childSlice13 (accepts 7) c238119 1 1) := PLift.up <| by decide +kernel
private def batch238119_2 : PLift (childSlice13 (accepts 7) c238119 2 2) := PLift.up <| by decide +kernel
private def batch238119_4 : PLift (childSlice13 (accepts 7) c238119 4 3) := PLift.up <| by decide +kernel
private def closed238119 : PLift (accepts 8 n238119 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch238119_0.down
  apply suffixOfSlice13 batch238119_1.down
  apply suffixOfSlice13 batch238119_2.down
  apply suffixOfSlice13 batch238119_4.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def batch8211_0 : PLift (childSlice13 (accepts 8) c8211 0 1) := PLift.up <| sliceOne13 (x := n238119) (by decide +kernel) closed238119.down
private def batch8211_1 : PLift (childSlice13 (accepts 8) c8211 1 1) := PLift.up <| by decide +kernel
private def batch8211_2 : PLift (childSlice13 (accepts 8) c8211 2 1) := PLift.up <| by decide +kernel
private def batch8211_3 : PLift (childSlice13 (accepts 8) c8211 3 3) := PLift.up <| by decide +kernel
private def closed8211 : PLift (accepts 9 n8211 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch8211_0.down
  apply suffixOfSlice13 batch8211_1.down
  apply suffixOfSlice13 batch8211_2.down
  apply suffixOfSlice13 batch8211_3.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch357_0 : PLift (childSlice13 (accepts 9) c357 0 1) := PLift.up <| sliceOne13 (x := n6783) (by decide +kernel) closed6783.down
private def batch357_1 : PLift (childSlice13 (accepts 9) c357 1 1) := PLift.up <| sliceOne13 (x := n128877) (by decide +kernel) closed128877.down
private def batch357_2 : PLift (childSlice13 (accepts 9) c357 2 1) := PLift.up <| by decide +kernel
private def batch357_3 : PLift (childSlice13 (accepts 9) c357 3 1) := PLift.up <| sliceOne13 (x := n8211) (by decide +kernel) closed8211.down
private def batch357_4 : PLift (childSlice13 (accepts 9) c357 4 1) := PLift.up <| by decide +kernel
private def batch357_5 : PLift (childSlice13 (accepts 9) c357 5 1) := PLift.up <| by decide +kernel
private def batch357_6 : PLift (childSlice13 (accepts 9) c357 6 1) := PLift.up <| by decide +kernel
private def closed357 : PLift (accepts 10 n357 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch357_0.down
  apply suffixOfSlice13 batch357_1.down
  apply suffixOfSlice13 batch357_2.down
  apply suffixOfSlice13 batch357_3.down
  apply suffixOfSlice13 batch357_4.down
  apply suffixOfSlice13 batch357_5.down
  apply suffixOfSlice13 batch357_6.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n6069 : KernelNode13 := ⟨[(3,1),(7,1),(17,2)],6069,9824,0,primeAtlas.drop 5⟩
private abbrev c6069 := children 8 n6069
private def n115311 : KernelNode13 := ⟨[(3,1),(7,1),(17,2),(19,1)],115311,196480,0,primeAtlas.drop 6⟩
private abbrev c115311 := children 7 n115311
private def batch115311_0 : PLift (childSlice13 (accepts 8) c115311 0 1) := PLift.up <| by decide +kernel
private def batch115311_1 : PLift (childSlice13 (accepts 8) c115311 1 1) := PLift.up <| by decide +kernel
private def batch115311_2 : PLift (childSlice13 (accepts 8) c115311 2 1) := PLift.up <| by decide +kernel
private def batch115311_3 : PLift (childSlice13 (accepts 8) c115311 3 3) := PLift.up <| by decide +kernel
private def closed115311 : PLift (accepts 9 n115311 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch115311_0.down
  apply suffixOfSlice13 batch115311_1.down
  apply suffixOfSlice13 batch115311_2.down
  apply suffixOfSlice13 batch115311_3.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n139587 : KernelNode13 := ⟨[(3,1),(7,1),(17,2),(23,1)],139587,235776,0,primeAtlas.drop 7⟩
private abbrev c139587 := children 7 n139587
private def batch139587_0 : PLift (childSlice13 (accepts 8) c139587 0 1) := PLift.up <| by decide +kernel
private def batch139587_1 : PLift (childSlice13 (accepts 8) c139587 1 2) := PLift.up <| by decide +kernel
private def closed139587 : PLift (accepts 9 n139587 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch139587_0.down
  apply suffixOfSlice13 batch139587_1.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch6069_0 : PLift (childSlice13 (accepts 9) c6069 0 1) := PLift.up <| sliceOne13 (x := n115311) (by decide +kernel) closed115311.down
private def batch6069_1 : PLift (childSlice13 (accepts 9) c6069 1 1) := PLift.up <| by decide +kernel
private def batch6069_2 : PLift (childSlice13 (accepts 9) c6069 2 1) := PLift.up <| sliceOne13 (x := n139587) (by decide +kernel) closed139587.down
private def batch6069_3 : PLift (childSlice13 (accepts 9) c6069 3 2) := PLift.up <| by decide +kernel
private def closed6069 : PLift (accepts 10 n6069 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch6069_0.down
  apply suffixOfSlice13 batch6069_1.down
  apply suffixOfSlice13 batch6069_2.down
  apply suffixOfSlice13 batch6069_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n399 : KernelNode13 := ⟨[(3,1),(7,1),(19,1)],399,640,0,primeAtlas.drop 6⟩
private abbrev c399 := children 8 n399
private def n9177 : KernelNode13 := ⟨[(3,1),(7,1),(19,1),(23,1)],9177,15360,0,primeAtlas.drop 7⟩
private abbrev c9177 := children 7 n9177
private def n266133 : KernelNode13 := ⟨[(3,1),(7,1),(19,1),(23,1),(29,1)],266133,460800,39,primeAtlas.drop 8⟩
private abbrev c266133 := children 6 n266133
private def batch266133_0 : PLift (childSlice13 (accepts 7) c266133 0 1) := PLift.up <| by decide +kernel
private def batch266133_1 : PLift (childSlice13 (accepts 7) c266133 1 5) := PLift.up <| by decide +kernel
private def closed266133 : PLift (accepts 8 n266133 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch266133_0.down
  apply suffixOfSlice13 batch266133_1.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch9177_0 : PLift (childSlice13 (accepts 8) c9177 0 1) := PLift.up <| sliceOne13 (x := n266133) (by decide +kernel) closed266133.down
private def batch9177_1 : PLift (childSlice13 (accepts 8) c9177 1 1) := PLift.up <| by decide +kernel
private def batch9177_2 : PLift (childSlice13 (accepts 8) c9177 2 4) := PLift.up <| by decide +kernel
private def closed9177 : PLift (accepts 9 n9177 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch9177_0.down
  apply suffixOfSlice13 batch9177_1.down
  apply suffixOfSlice13 batch9177_2.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch399_0 : PLift (childSlice13 (accepts 9) c399 0 1) := PLift.up <| sliceOne13 (x := n9177) (by decide +kernel) closed9177.down
private def batch399_1 : PLift (childSlice13 (accepts 9) c399 1 2) := PLift.up <| by decide +kernel
private def batch399_3 : PLift (childSlice13 (accepts 9) c399 3 1) := PLift.up <| by decide +kernel
private def closed399 : PLift (accepts 10 n399 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch399_0.down
  apply suffixOfSlice13 batch399_1.down
  apply suffixOfSlice13 batch399_3.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch21_0 : PLift (childSlice13 (accepts 10) c21 0 1) := PLift.up <| sliceOne13 (x := n231) (by decide +kernel) closed231.down
private def batch21_1 : PLift (childSlice13 (accepts 10) c21 1 1) := PLift.up <| sliceOne13 (x := n2541) (by decide +kernel) closed2541.down
private def batch21_2 : PLift (childSlice13 (accepts 10) c21 2 2) := PLift.up <| by decide +kernel
private def batch21_4 : PLift (childSlice13 (accepts 10) c21 4 1) := PLift.up <| by decide +kernel
private def batch21_5 : PLift (childSlice13 (accepts 10) c21 5 1) := PLift.up <| sliceOne13 (x := n273) (by decide +kernel) closed273.down
private def batch21_6 : PLift (childSlice13 (accepts 10) c21 6 1) := PLift.up <| sliceOne13 (x := n3549) (by decide +kernel) closed3549.down
private def batch21_7 : PLift (childSlice13 (accepts 10) c21 7 2) := PLift.up <| by decide +kernel
private def batch21_9 : PLift (childSlice13 (accepts 10) c21 9 1) := PLift.up <| sliceOne13 (x := n357) (by decide +kernel) closed357.down
private def batch21_10 : PLift (childSlice13 (accepts 10) c21 10 1) := PLift.up <| sliceOne13 (x := n6069) (by decide +kernel) closed6069.down
private def batch21_11 : PLift (childSlice13 (accepts 10) c21 11 1) := PLift.up <| by decide +kernel
private def batch21_12 : PLift (childSlice13 (accepts 10) c21 12 1) := PLift.up <| sliceOne13 (x := n399) (by decide +kernel) closed399.down
private def batch21_13 : PLift (childSlice13 (accepts 10) c21 13 1) := PLift.up <| by decide +kernel
private def batch21_14 : PLift (childSlice13 (accepts 10) c21 14 1) := PLift.up <| by decide +kernel
private def batch21_15 : PLift (childSlice13 (accepts 10) c21 15 1) := PLift.up <| by decide +kernel
private def closed21 : PLift (accepts 11 n21 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch21_0.down
  apply suffixOfSlice13 batch21_1.down
  apply suffixOfSlice13 batch21_2.down
  apply suffixOfSlice13 batch21_4.down
  apply suffixOfSlice13 batch21_5.down
  apply suffixOfSlice13 batch21_6.down
  apply suffixOfSlice13 batch21_7.down
  apply suffixOfSlice13 batch21_9.down
  apply suffixOfSlice13 batch21_10.down
  apply suffixOfSlice13 batch21_11.down
  apply suffixOfSlice13 batch21_12.down
  apply suffixOfSlice13 batch21_13.down
  apply suffixOfSlice13 batch21_14.down
  apply suffixOfSlice13 batch21_15.down
  exact suffixEnd13 (i := 16) (by decide +kernel)

private def n147 : KernelNode13 := ⟨[(3,1),(7,2)],147,228,0,primeAtlas.drop 2⟩
private abbrev c147 := children 9 n147
private def n1617 : KernelNode13 := ⟨[(3,1),(7,2),(11,1)],1617,2736,0,primeAtlas.drop 3⟩
private abbrev c1617 := children 8 n1617
private def batch1617_0 : PLift (childSlice13 (accepts 9) c1617 0 11) := PLift.up <| by decide +kernel
private def batch1617_11 : PLift (childSlice13 (accepts 9) c1617 11 1) := PLift.up <| by decide +kernel
private def batch1617_12 : PLift (childSlice13 (accepts 9) c1617 12 2) := PLift.up <| by decide +kernel
private def batch1617_14 : PLift (childSlice13 (accepts 9) c1617 14 1) := PLift.up <| by decide +kernel
private def closed1617 : PLift (accepts 10 n1617 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch1617_0.down
  apply suffixOfSlice13 batch1617_11.down
  apply suffixOfSlice13 batch1617_12.down
  apply suffixOfSlice13 batch1617_14.down
  exact suffixEnd13 (i := 15) (by decide +kernel)

private def n1911 : KernelNode13 := ⟨[(3,1),(7,2),(13,1)],1911,3192,0,primeAtlas.drop 4⟩
private abbrev c1911 := children 8 n1911
private def batch1911_0 : PLift (childSlice13 (accepts 9) c1911 0 9) := PLift.up <| by decide +kernel
private def batch1911_9 : PLift (childSlice13 (accepts 9) c1911 9 1) := PLift.up <| by decide +kernel
private def closed1911 : PLift (accepts 10 n1911 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch1911_0.down
  apply suffixOfSlice13 batch1911_9.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n2499 : KernelNode13 := ⟨[(3,1),(7,2),(17,1)],2499,4104,0,primeAtlas.drop 5⟩
private abbrev c2499 := children 8 n2499
private def n57477 : KernelNode13 := ⟨[(3,1),(7,2),(17,1),(23,1)],57477,98496,0,primeAtlas.drop 7⟩
private abbrev c57477 := children 7 n57477
private def n1666833 : KernelNode13 := ⟨[(3,1),(7,2),(17,1),(23,1),(29,1)],1666833,2954880,67,primeAtlas.drop 8⟩
private abbrev c1666833 := children 6 n1666833
private def batch1666833_0 : PLift (childSlice13 (accepts 7) c1666833 0 2) := PLift.up <| by decide +kernel
private def batch1666833_2 : PLift (childSlice13 (accepts 7) c1666833 2 3) := PLift.up <| by decide +kernel
private def batch1666833_5 : PLift (childSlice13 (accepts 7) c1666833 5 1) := PLift.up <| by decide +kernel
private def closed1666833 : PLift (accepts 8 n1666833 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch1666833_0.down
  apply suffixOfSlice13 batch1666833_2.down
  apply suffixOfSlice13 batch1666833_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch57477_0 : PLift (childSlice13 (accepts 8) c57477 0 1) := PLift.up <| sliceOne13 (x := n1666833) (by decide +kernel) closed1666833.down
private def batch57477_1 : PLift (childSlice13 (accepts 8) c57477 1 1) := PLift.up <| by decide +kernel
private def batch57477_2 : PLift (childSlice13 (accepts 8) c57477 2 1) := PLift.up <| by decide +kernel
private def batch57477_3 : PLift (childSlice13 (accepts 8) c57477 3 2) := PLift.up <| by decide +kernel
private def closed57477 : PLift (accepts 9 n57477 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch57477_0.down
  apply suffixOfSlice13 batch57477_1.down
  apply suffixOfSlice13 batch57477_2.down
  apply suffixOfSlice13 batch57477_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch2499_0 : PLift (childSlice13 (accepts 9) c2499 0 2) := PLift.up <| by decide +kernel
private def batch2499_2 : PLift (childSlice13 (accepts 9) c2499 2 1) := PLift.up <| sliceOne13 (x := n57477) (by decide +kernel) closed57477.down
private def batch2499_3 : PLift (childSlice13 (accepts 9) c2499 3 1) := PLift.up <| by decide +kernel
private def batch2499_4 : PLift (childSlice13 (accepts 9) c2499 4 1) := PLift.up <| by decide +kernel
private def batch2499_5 : PLift (childSlice13 (accepts 9) c2499 5 1) := PLift.up <| by decide +kernel
private def closed2499 : PLift (accepts 10 n2499 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch2499_0.down
  apply suffixOfSlice13 batch2499_2.down
  apply suffixOfSlice13 batch2499_3.down
  apply suffixOfSlice13 batch2499_4.down
  apply suffixOfSlice13 batch2499_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch147_0 : PLift (childSlice13 (accepts 10) c147 0 1) := PLift.up <| sliceOne13 (x := n1617) (by decide +kernel) closed1617.down
private def batch147_1 : PLift (childSlice13 (accepts 10) c147 1 1) := PLift.up <| by decide +kernel
private def batch147_2 : PLift (childSlice13 (accepts 10) c147 2 2) := PLift.up <| by decide +kernel
private def batch147_4 : PLift (childSlice13 (accepts 10) c147 4 1) := PLift.up <| sliceOne13 (x := n1911) (by decide +kernel) closed1911.down
private def batch147_5 : PLift (childSlice13 (accepts 10) c147 5 2) := PLift.up <| by decide +kernel
private def batch147_7 : PLift (childSlice13 (accepts 10) c147 7 1) := PLift.up <| sliceOne13 (x := n2499) (by decide +kernel) closed2499.down
private def batch147_8 : PLift (childSlice13 (accepts 10) c147 8 1) := PLift.up <| by decide +kernel
private def batch147_9 : PLift (childSlice13 (accepts 10) c147 9 1) := PLift.up <| by decide +kernel
private def batch147_10 : PLift (childSlice13 (accepts 10) c147 10 1) := PLift.up <| by decide +kernel
private def batch147_11 : PLift (childSlice13 (accepts 10) c147 11 1) := PLift.up <| by decide +kernel
private def closed147 : PLift (accepts 11 n147 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch147_0.down
  apply suffixOfSlice13 batch147_1.down
  apply suffixOfSlice13 batch147_2.down
  apply suffixOfSlice13 batch147_4.down
  apply suffixOfSlice13 batch147_5.down
  apply suffixOfSlice13 batch147_7.down
  apply suffixOfSlice13 batch147_8.down
  apply suffixOfSlice13 batch147_9.down
  apply suffixOfSlice13 batch147_10.down
  apply suffixOfSlice13 batch147_11.down
  exact suffixEnd13 (i := 12) (by decide +kernel)

private def n1029 : KernelNode13 := ⟨[(3,1),(7,3)],1029,1600,0,primeAtlas.drop 2⟩
private abbrev c1029 := children 9 n1029
private def batch1029_0 : PLift (childSlice13 (accepts 10) c1029 0 1) := PLift.up <| by decide +kernel
private def batch1029_1 : PLift (childSlice13 (accepts 10) c1029 1 2) := PLift.up <| by decide +kernel
private def batch1029_3 : PLift (childSlice13 (accepts 10) c1029 3 2) := PLift.up <| by decide +kernel
private def batch1029_5 : PLift (childSlice13 (accepts 10) c1029 5 1) := PLift.up <| by decide +kernel
private def batch1029_6 : PLift (childSlice13 (accepts 10) c1029 6 2) := PLift.up <| by decide +kernel
private def closed1029 : PLift (accepts 11 n1029 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch1029_0.down
  apply suffixOfSlice13 batch1029_1.down
  apply suffixOfSlice13 batch1029_3.down
  apply suffixOfSlice13 batch1029_5.down
  apply suffixOfSlice13 batch1029_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n33 : KernelNode13 := ⟨[(3,1),(11,1)],33,48,0,primeAtlas.drop 3⟩
private abbrev c33 := children 9 n33
private def n429 : KernelNode13 := ⟨[(3,1),(11,1),(13,1)],429,672,0,primeAtlas.drop 4⟩
private abbrev c429 := children 8 n429
private def n7293 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1)],7293,12096,0,primeAtlas.drop 5⟩
private abbrev c7293 := children 7 n7293
private def n138567 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1)],138567,241920,39,primeAtlas.drop 6⟩
private abbrev c138567 := children 6 n138567
private def n3187041 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1),(23,1)],3187041,5806080,39,primeAtlas.drop 7⟩
private abbrev c3187041 := children 5 n3187041
private def n92424189 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)],92424189,174182400,39,primeAtlas.drop 8⟩
private abbrev c92424189 := children 4 n92424189
private def n2865149859 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1)],2865149859,5573836800,39,primeAtlas.drop 9⟩
private abbrev c2865149859 := children 3 n2865149859
private def batch2865149859_0 : PLift (childSlice13 (accepts 4) c2865149859 0 12) := PLift.up <| by decide +kernel
private def batch2865149859_12 : PLift (childSlice13 (accepts 4) c2865149859 12 12) := PLift.up <| by decide +kernel
private def batch2865149859_24 : PLift (childSlice13 (accepts 4) c2865149859 24 12) := PLift.up <| by decide +kernel
private def batch2865149859_36 : PLift (childSlice13 (accepts 4) c2865149859 36 3) := PLift.up <| by decide +kernel
private def closed2865149859 : PLift (accepts 5 n2865149859 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 3) (by decide +kernel)
  apply suffixOfSlice13 batch2865149859_0.down
  apply suffixOfSlice13 batch2865149859_12.down
  apply suffixOfSlice13 batch2865149859_24.down
  apply suffixOfSlice13 batch2865149859_36.down
  exact suffixEnd13 (i := 39) (by decide +kernel)

private def batch92424189_0 : PLift (childSlice13 (accepts 5) c92424189 0 1) := PLift.up <| sliceOne13 (x := n2865149859) (by decide +kernel) closed2865149859.down
private def batch92424189_1 : PLift (childSlice13 (accepts 5) c92424189 1 12) := PLift.up <| by decide +kernel
private def batch92424189_13 : PLift (childSlice13 (accepts 5) c92424189 13 10) := PLift.up <| by decide +kernel
private def closed92424189 : PLift (accepts 6 n92424189 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch92424189_0.down
  apply suffixOfSlice13 batch92424189_1.down
  apply suffixOfSlice13 batch92424189_13.down
  exact suffixEnd13 (i := 23) (by decide +kernel)

private def n98798271 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1),(23,1),(31,1)],98798271,185794560,39,primeAtlas.drop 9⟩
private abbrev c98798271 := children 4 n98798271
private def batch98798271_0 : PLift (childSlice13 (accepts 5) c98798271 0 12) := PLift.up <| by decide +kernel
private def batch98798271_12 : PLift (childSlice13 (accepts 5) c98798271 12 7) := PLift.up <| by decide +kernel
private def closed98798271 : PLift (accepts 6 n98798271 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch98798271_0.down
  apply suffixOfSlice13 batch98798271_12.down
  exact suffixEnd13 (i := 19) (by decide +kernel)

private def batch3187041_0 : PLift (childSlice13 (accepts 6) c3187041 0 1) := PLift.up <| sliceOne13 (x := n92424189) (by decide +kernel) closed92424189.down
private def batch3187041_1 : PLift (childSlice13 (accepts 6) c3187041 1 2) := PLift.up <| by decide +kernel
private def batch3187041_3 : PLift (childSlice13 (accepts 6) c3187041 3 1) := PLift.up <| sliceOne13 (x := n98798271) (by decide +kernel) closed98798271.down
private def batch3187041_4 : PLift (childSlice13 (accepts 6) c3187041 4 4) := PLift.up <| by decide +kernel
private def batch3187041_8 : PLift (childSlice13 (accepts 6) c3187041 8 1) := PLift.up <| by decide +kernel
private def batch3187041_9 : PLift (childSlice13 (accepts 6) c3187041 9 5) := PLift.up <| by decide +kernel
private def batch3187041_14 : PLift (childSlice13 (accepts 6) c3187041 14 4) := PLift.up <| by decide +kernel
private def closed3187041 : PLift (accepts 7 n3187041 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch3187041_0.down
  apply suffixOfSlice13 batch3187041_1.down
  apply suffixOfSlice13 batch3187041_3.down
  apply suffixOfSlice13 batch3187041_4.down
  apply suffixOfSlice13 batch3187041_8.down
  apply suffixOfSlice13 batch3187041_9.down
  apply suffixOfSlice13 batch3187041_14.down
  exact suffixEnd13 (i := 18) (by decide +kernel)

private def n4018443 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1),(29,1)],4018443,7257600,39,primeAtlas.drop 8⟩
private abbrev c4018443 := children 5 n4018443
private def n124571733 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1),(29,1),(31,1)],124571733,232243200,39,primeAtlas.drop 9⟩
private abbrev c124571733 := children 4 n124571733
private def batch124571733_0 : PLift (childSlice13 (accepts 5) c124571733 0 12) := PLift.up <| by decide +kernel
private def batch124571733_12 : PLift (childSlice13 (accepts 5) c124571733 12 4) := PLift.up <| by decide +kernel
private def closed124571733 : PLift (accepts 6 n124571733 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch124571733_0.down
  apply suffixOfSlice13 batch124571733_12.down
  exact suffixEnd13 (i := 16) (by decide +kernel)

private def batch4018443_0 : PLift (childSlice13 (accepts 6) c4018443 0 1) := PLift.up <| sliceOne13 (x := n124571733) (by decide +kernel) closed124571733.down
private def batch4018443_1 : PLift (childSlice13 (accepts 6) c4018443 1 3) := PLift.up <| by decide +kernel
private def batch4018443_4 : PLift (childSlice13 (accepts 6) c4018443 4 2) := PLift.up <| by decide +kernel
private def batch4018443_6 : PLift (childSlice13 (accepts 6) c4018443 6 5) := PLift.up <| by decide +kernel
private def closed4018443 : PLift (accepts 7 n4018443 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4018443_0.down
  apply suffixOfSlice13 batch4018443_1.down
  apply suffixOfSlice13 batch4018443_4.down
  apply suffixOfSlice13 batch4018443_6.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def n4295577 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1),(31,1)],4295577,7741440,39,primeAtlas.drop 9⟩
private abbrev c4295577 := children 5 n4295577
private def batch4295577_0 : PLift (childSlice13 (accepts 6) c4295577 0 4) := PLift.up <| by decide +kernel
private def batch4295577_4 : PLift (childSlice13 (accepts 6) c4295577 4 5) := PLift.up <| by decide +kernel
private def closed4295577 : PLift (accepts 7 n4295577 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4295577_0.down
  apply suffixOfSlice13 batch4295577_4.down
  exact suffixEnd13 (i := 9) (by decide +kernel)

private def batch138567_0 : PLift (childSlice13 (accepts 7) c138567 0 1) := PLift.up <| sliceOne13 (x := n3187041) (by decide +kernel) closed3187041.down
private def batch138567_1 : PLift (childSlice13 (accepts 7) c138567 1 1) := PLift.up <| by decide +kernel
private def batch138567_2 : PLift (childSlice13 (accepts 7) c138567 2 1) := PLift.up <| by decide +kernel
private def batch138567_3 : PLift (childSlice13 (accepts 7) c138567 3 1) := PLift.up <| sliceOne13 (x := n4018443) (by decide +kernel) closed4018443.down
private def batch138567_4 : PLift (childSlice13 (accepts 7) c138567 4 1) := PLift.up <| by decide +kernel
private def batch138567_5 : PLift (childSlice13 (accepts 7) c138567 5 1) := PLift.up <| sliceOne13 (x := n4295577) (by decide +kernel) closed4295577.down
private def batch138567_6 : PLift (childSlice13 (accepts 7) c138567 6 3) := PLift.up <| by decide +kernel
private def batch138567_9 : PLift (childSlice13 (accepts 7) c138567 9 3) := PLift.up <| by decide +kernel
private def batch138567_12 : PLift (childSlice13 (accepts 7) c138567 12 1) := PLift.up <| by decide +kernel
private def closed138567 : PLift (accepts 8 n138567 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch138567_0.down
  apply suffixOfSlice13 batch138567_1.down
  apply suffixOfSlice13 batch138567_2.down
  apply suffixOfSlice13 batch138567_3.down
  apply suffixOfSlice13 batch138567_4.down
  apply suffixOfSlice13 batch138567_5.down
  apply suffixOfSlice13 batch138567_6.down
  apply suffixOfSlice13 batch138567_9.down
  apply suffixOfSlice13 batch138567_12.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def n2632773 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,2)],2632773,4608576,39,primeAtlas.drop 6⟩
private abbrev c2632773 := children 6 n2632773
private def batch2632773_0 : PLift (childSlice13 (accepts 7) c2632773 0 1) := PLift.up <| by decide +kernel
private def batch2632773_1 : PLift (childSlice13 (accepts 7) c2632773 1 3) := PLift.up <| by decide +kernel
private def batch2632773_4 : PLift (childSlice13 (accepts 7) c2632773 4 4) := PLift.up <| by decide +kernel
private def closed2632773 : PLift (accepts 8 n2632773 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch2632773_0.down
  apply suffixOfSlice13 batch2632773_1.down
  apply suffixOfSlice13 batch2632773_4.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n167739 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(23,1)],167739,290304,23,primeAtlas.drop 7⟩
private abbrev c167739 := children 6 n167739
private def n4864431 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(23,1),(29,1)],4864431,8709120,23,primeAtlas.drop 8⟩
private abbrev c4864431 := children 5 n4864431
private def n150797361 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(23,1),(29,1),(31,1)],150797361,278691840,23,primeAtlas.drop 9⟩
private abbrev c150797361 := children 4 n150797361
private def batch150797361_0 : PLift (childSlice13 (accepts 5) c150797361 0 12) := PLift.up <| by decide +kernel
private def batch150797361_12 : PLift (childSlice13 (accepts 5) c150797361 12 2) := PLift.up <| by decide +kernel
private def closed150797361 : PLift (accepts 6 n150797361 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 4) (by decide +kernel)
  apply suffixOfSlice13 batch150797361_0.down
  apply suffixOfSlice13 batch150797361_12.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def batch4864431_0 : PLift (childSlice13 (accepts 6) c4864431 0 1) := PLift.up <| sliceOne13 (x := n150797361) (by decide +kernel) closed150797361.down
private def batch4864431_1 : PLift (childSlice13 (accepts 6) c4864431 1 2) := PLift.up <| by decide +kernel
private def batch4864431_3 : PLift (childSlice13 (accepts 6) c4864431 3 5) := PLift.up <| by decide +kernel
private def batch4864431_8 : PLift (childSlice13 (accepts 6) c4864431 8 2) := PLift.up <| by decide +kernel
private def closed4864431 : PLift (accepts 7 n4864431 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch4864431_0.down
  apply suffixOfSlice13 batch4864431_1.down
  apply suffixOfSlice13 batch4864431_3.down
  apply suffixOfSlice13 batch4864431_8.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n5199909 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(23,1),(31,1)],5199909,9289728,23,primeAtlas.drop 9⟩
private abbrev c5199909 := children 5 n5199909
private def batch5199909_0 : PLift (childSlice13 (accepts 6) c5199909 0 2) := PLift.up <| by decide +kernel
private def batch5199909_2 : PLift (childSlice13 (accepts 6) c5199909 2 4) := PLift.up <| by decide +kernel
private def batch5199909_6 : PLift (childSlice13 (accepts 6) c5199909 6 2) := PLift.up <| by decide +kernel
private def closed5199909 : PLift (accepts 7 n5199909 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5199909_0.down
  apply suffixOfSlice13 batch5199909_2.down
  apply suffixOfSlice13 batch5199909_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def batch167739_0 : PLift (childSlice13 (accepts 7) c167739 0 1) := PLift.up <| sliceOne13 (x := n4864431) (by decide +kernel) closed4864431.down
private def batch167739_1 : PLift (childSlice13 (accepts 7) c167739 1 1) := PLift.up <| by decide +kernel
private def batch167739_2 : PLift (childSlice13 (accepts 7) c167739 2 1) := PLift.up <| sliceOne13 (x := n5199909) (by decide +kernel) closed5199909.down
private def batch167739_3 : PLift (childSlice13 (accepts 7) c167739 3 1) := PLift.up <| by decide +kernel
private def batch167739_4 : PLift (childSlice13 (accepts 7) c167739 4 1) := PLift.up <| by decide +kernel
private def batch167739_5 : PLift (childSlice13 (accepts 7) c167739 5 3) := PLift.up <| by decide +kernel
private def closed167739 : PLift (accepts 8 n167739 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch167739_0.down
  apply suffixOfSlice13 batch167739_1.down
  apply suffixOfSlice13 batch167739_2.down
  apply suffixOfSlice13 batch167739_3.down
  apply suffixOfSlice13 batch167739_4.down
  apply suffixOfSlice13 batch167739_5.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n3857997 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(23,2)],3857997,6689088,23,primeAtlas.drop 7⟩
private abbrev c3857997 := children 6 n3857997
private def batch3857997_0 : PLift (childSlice13 (accepts 7) c3857997 0 3) := PLift.up <| by decide +kernel
private def batch3857997_3 : PLift (childSlice13 (accepts 7) c3857997 3 2) := PLift.up <| by decide +kernel
private def closed3857997 : PLift (accepts 8 n3857997 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch3857997_0.down
  apply suffixOfSlice13 batch3857997_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n211497 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(29,1)],211497,362880,39,primeAtlas.drop 8⟩
private abbrev c211497 := children 6 n211497
private def n6556407 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,1),(29,1),(31,1)],6556407,11612160,39,primeAtlas.drop 9⟩
private abbrev c6556407 := children 5 n6556407
private def batch6556407_0 : PLift (childSlice13 (accepts 6) c6556407 0 2) := PLift.up <| by decide +kernel
private def batch6556407_2 : PLift (childSlice13 (accepts 6) c6556407 2 4) := PLift.up <| by decide +kernel
private def closed6556407 : PLift (accepts 7 n6556407 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch6556407_0.down
  apply suffixOfSlice13 batch6556407_2.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch211497_0 : PLift (childSlice13 (accepts 7) c211497 0 1) := PLift.up <| sliceOne13 (x := n6556407) (by decide +kernel) closed6556407.down
private def batch211497_1 : PLift (childSlice13 (accepts 7) c211497 1 1) := PLift.up <| by decide +kernel
private def batch211497_2 : PLift (childSlice13 (accepts 7) c211497 2 2) := PLift.up <| by decide +kernel
private def closed211497 : PLift (accepts 8 n211497 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch211497_0.down
  apply suffixOfSlice13 batch211497_1.down
  apply suffixOfSlice13 batch211497_2.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch7293_0 : PLift (childSlice13 (accepts 8) c7293 0 1) := PLift.up <| sliceOne13 (x := n138567) (by decide +kernel) closed138567.down
private def batch7293_1 : PLift (childSlice13 (accepts 8) c7293 1 1) := PLift.up <| sliceOne13 (x := n2632773) (by decide +kernel) closed2632773.down
private def batch7293_2 : PLift (childSlice13 (accepts 8) c7293 2 1) := PLift.up <| by decide +kernel
private def batch7293_3 : PLift (childSlice13 (accepts 8) c7293 3 1) := PLift.up <| sliceOne13 (x := n167739) (by decide +kernel) closed167739.down
private def batch7293_4 : PLift (childSlice13 (accepts 8) c7293 4 1) := PLift.up <| sliceOne13 (x := n3857997) (by decide +kernel) closed3857997.down
private def batch7293_5 : PLift (childSlice13 (accepts 8) c7293 5 1) := PLift.up <| by decide +kernel
private def batch7293_6 : PLift (childSlice13 (accepts 8) c7293 6 1) := PLift.up <| sliceOne13 (x := n211497) (by decide +kernel) closed211497.down
private def batch7293_7 : PLift (childSlice13 (accepts 8) c7293 7 3) := PLift.up <| by decide +kernel
private def closed7293 : PLift (accepts 9 n7293 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch7293_0.down
  apply suffixOfSlice13 batch7293_1.down
  apply suffixOfSlice13 batch7293_2.down
  apply suffixOfSlice13 batch7293_3.down
  apply suffixOfSlice13 batch7293_4.down
  apply suffixOfSlice13 batch7293_5.down
  apply suffixOfSlice13 batch7293_6.down
  apply suffixOfSlice13 batch7293_7.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n123981 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,2)],123981,206304,0,primeAtlas.drop 5⟩
private abbrev c123981 := children 7 n123981
private def n2355639 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,2),(19,1)],2355639,4126080,39,primeAtlas.drop 6⟩
private abbrev c2355639 := children 6 n2355639
private def batch2355639_0 : PLift (childSlice13 (accepts 7) c2355639 0 1) := PLift.up <| by decide +kernel
private def batch2355639_1 : PLift (childSlice13 (accepts 7) c2355639 1 3) := PLift.up <| by decide +kernel
private def batch2355639_4 : PLift (childSlice13 (accepts 7) c2355639 4 4) := PLift.up <| by decide +kernel
private def closed2355639 : PLift (accepts 8 n2355639 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch2355639_0.down
  apply suffixOfSlice13 batch2355639_1.down
  apply suffixOfSlice13 batch2355639_4.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n2851563 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(17,2),(23,1)],2851563,4951296,23,primeAtlas.drop 7⟩
private abbrev c2851563 := children 6 n2851563
private def batch2851563_0 : PLift (childSlice13 (accepts 7) c2851563 0 2) := PLift.up <| by decide +kernel
private def batch2851563_2 : PLift (childSlice13 (accepts 7) c2851563 2 3) := PLift.up <| by decide +kernel
private def closed2851563 : PLift (accepts 8 n2851563 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch2851563_0.down
  apply suffixOfSlice13 batch2851563_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch123981_0 : PLift (childSlice13 (accepts 8) c123981 0 1) := PLift.up <| sliceOne13 (x := n2355639) (by decide +kernel) closed2355639.down
private def batch123981_1 : PLift (childSlice13 (accepts 8) c123981 1 1) := PLift.up <| by decide +kernel
private def batch123981_2 : PLift (childSlice13 (accepts 8) c123981 2 1) := PLift.up <| sliceOne13 (x := n2851563) (by decide +kernel) closed2851563.down
private def batch123981_3 : PLift (childSlice13 (accepts 8) c123981 3 2) := PLift.up <| by decide +kernel
private def batch123981_5 : PLift (childSlice13 (accepts 8) c123981 5 1) := PLift.up <| by decide +kernel
private def closed123981 : PLift (accepts 9 n123981 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch123981_0.down
  apply suffixOfSlice13 batch123981_1.down
  apply suffixOfSlice13 batch123981_2.down
  apply suffixOfSlice13 batch123981_3.down
  apply suffixOfSlice13 batch123981_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n8151 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(19,1)],8151,13440,0,primeAtlas.drop 6⟩
private abbrev c8151 := children 7 n8151
private def n187473 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(19,1),(23,1)],187473,322560,42,primeAtlas.drop 7⟩
private abbrev c187473 := children 6 n187473
private def n5436717 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(19,1),(23,1),(29,1)],5436717,9676800,42,primeAtlas.drop 8⟩
private abbrev c5436717 := children 5 n5436717
private def batch5436717_0 : PLift (childSlice13 (accepts 6) c5436717 0 1) := PLift.up <| by decide +kernel
private def batch5436717_1 : PLift (childSlice13 (accepts 6) c5436717 1 6) := PLift.up <| by decide +kernel
private def batch5436717_7 : PLift (childSlice13 (accepts 6) c5436717 7 3) := PLift.up <| by decide +kernel
private def closed5436717 : PLift (accepts 7 n5436717 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch5436717_0.down
  apply suffixOfSlice13 batch5436717_1.down
  apply suffixOfSlice13 batch5436717_7.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def batch187473_0 : PLift (childSlice13 (accepts 7) c187473 0 1) := PLift.up <| sliceOne13 (x := n5436717) (by decide +kernel) closed5436717.down
private def batch187473_1 : PLift (childSlice13 (accepts 7) c187473 1 1) := PLift.up <| by decide +kernel
private def batch187473_2 : PLift (childSlice13 (accepts 7) c187473 2 1) := PLift.up <| by decide +kernel
private def batch187473_3 : PLift (childSlice13 (accepts 7) c187473 3 4) := PLift.up <| by decide +kernel
private def batch187473_7 : PLift (childSlice13 (accepts 7) c187473 7 1) := PLift.up <| by decide +kernel
private def closed187473 : PLift (accepts 8 n187473 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch187473_0.down
  apply suffixOfSlice13 batch187473_1.down
  apply suffixOfSlice13 batch187473_2.down
  apply suffixOfSlice13 batch187473_3.down
  apply suffixOfSlice13 batch187473_7.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def batch8151_0 : PLift (childSlice13 (accepts 8) c8151 0 1) := PLift.up <| sliceOne13 (x := n187473) (by decide +kernel) closed187473.down
private def batch8151_1 : PLift (childSlice13 (accepts 8) c8151 1 1) := PLift.up <| by decide +kernel
private def batch8151_2 : PLift (childSlice13 (accepts 8) c8151 2 1) := PLift.up <| by decide +kernel
private def batch8151_3 : PLift (childSlice13 (accepts 8) c8151 3 1) := PLift.up <| by decide +kernel
private def batch8151_4 : PLift (childSlice13 (accepts 8) c8151 4 3) := PLift.up <| by decide +kernel
private def closed8151 : PLift (accepts 9 n8151 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch8151_0.down
  apply suffixOfSlice13 batch8151_1.down
  apply suffixOfSlice13 batch8151_2.down
  apply suffixOfSlice13 batch8151_3.down
  apply suffixOfSlice13 batch8151_4.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n154869 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(19,2)],154869,256032,0,primeAtlas.drop 6⟩
private abbrev c154869 := children 7 n154869
private def n3561987 : KernelNode13 := ⟨[(3,1),(11,1),(13,1),(19,2),(23,1)],3561987,6144768,42,primeAtlas.drop 7⟩
private abbrev c3561987 := children 6 n3561987
private def batch3561987_0 : PLift (childSlice13 (accepts 7) c3561987 0 2) := PLift.up <| by decide +kernel
private def batch3561987_2 : PLift (childSlice13 (accepts 7) c3561987 2 3) := PLift.up <| by decide +kernel
private def closed3561987 : PLift (accepts 8 n3561987 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch3561987_0.down
  apply suffixOfSlice13 batch3561987_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch154869_0 : PLift (childSlice13 (accepts 8) c154869 0 1) := PLift.up <| sliceOne13 (x := n3561987) (by decide +kernel) closed3561987.down
private def batch154869_1 : PLift (childSlice13 (accepts 8) c154869 1 3) := PLift.up <| by decide +kernel
private def closed154869 : PLift (accepts 9 n154869 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch154869_0.down
  apply suffixOfSlice13 batch154869_1.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch429_0 : PLift (childSlice13 (accepts 9) c429 0 1) := PLift.up <| sliceOne13 (x := n7293) (by decide +kernel) closed7293.down
private def batch429_1 : PLift (childSlice13 (accepts 9) c429 1 1) := PLift.up <| sliceOne13 (x := n123981) (by decide +kernel) closed123981.down
private def batch429_2 : PLift (childSlice13 (accepts 9) c429 2 1) := PLift.up <| by decide +kernel
private def batch429_3 : PLift (childSlice13 (accepts 9) c429 3 1) := PLift.up <| sliceOne13 (x := n8151) (by decide +kernel) closed8151.down
private def batch429_4 : PLift (childSlice13 (accepts 9) c429 4 1) := PLift.up <| sliceOne13 (x := n154869) (by decide +kernel) closed154869.down
private def batch429_5 : PLift (childSlice13 (accepts 9) c429 5 1) := PLift.up <| by decide +kernel
private def batch429_6 : PLift (childSlice13 (accepts 9) c429 6 1) := PLift.up <| by decide +kernel
private def batch429_7 : PLift (childSlice13 (accepts 9) c429 7 1) := PLift.up <| by decide +kernel
private def closed429 : PLift (accepts 10 n429 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch429_0.down
  apply suffixOfSlice13 batch429_1.down
  apply suffixOfSlice13 batch429_2.down
  apply suffixOfSlice13 batch429_3.down
  apply suffixOfSlice13 batch429_4.down
  apply suffixOfSlice13 batch429_5.down
  apply suffixOfSlice13 batch429_6.down
  apply suffixOfSlice13 batch429_7.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n5577 : KernelNode13 := ⟨[(3,1),(11,1),(13,2)],5577,8784,0,primeAtlas.drop 4⟩
private abbrev c5577 := children 8 n5577
private def n94809 : KernelNode13 := ⟨[(3,1),(11,1),(13,2),(17,1)],94809,158112,0,primeAtlas.drop 5⟩
private abbrev c94809 := children 7 n94809
private def n1801371 : KernelNode13 := ⟨[(3,1),(11,1),(13,2),(17,1),(19,1)],1801371,3162240,39,primeAtlas.drop 6⟩
private abbrev c1801371 := children 6 n1801371
private def n41431533 : KernelNode13 := ⟨[(3,1),(11,1),(13,2),(17,1),(19,1),(23,1)],41431533,75893760,39,primeAtlas.drop 7⟩
private abbrev c41431533 := children 5 n41431533
private def batch41431533_0 : PLift (childSlice13 (accepts 6) c41431533 0 12) := PLift.up <| by decide +kernel
private def batch41431533_12 : PLift (childSlice13 (accepts 6) c41431533 12 1) := PLift.up <| by decide +kernel
private def closed41431533 : PLift (accepts 7 n41431533 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch41431533_0.down
  apply suffixOfSlice13 batch41431533_12.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def batch1801371_0 : PLift (childSlice13 (accepts 7) c1801371 0 1) := PLift.up <| sliceOne13 (x := n41431533) (by decide +kernel) closed41431533.down
private def batch1801371_1 : PLift (childSlice13 (accepts 7) c1801371 1 3) := PLift.up <| by decide +kernel
private def batch1801371_4 : PLift (childSlice13 (accepts 7) c1801371 4 3) := PLift.up <| by decide +kernel
private def batch1801371_7 : PLift (childSlice13 (accepts 7) c1801371 7 1) := PLift.up <| by decide +kernel
private def closed1801371 : PLift (accepts 8 n1801371 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch1801371_0.down
  apply suffixOfSlice13 batch1801371_1.down
  apply suffixOfSlice13 batch1801371_4.down
  apply suffixOfSlice13 batch1801371_7.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def n2180607 : KernelNode13 := ⟨[(3,1),(11,1),(13,2),(17,1),(23,1)],2180607,3794688,23,primeAtlas.drop 7⟩
private abbrev c2180607 := children 6 n2180607
private def batch2180607_0 : PLift (childSlice13 (accepts 7) c2180607 0 2) := PLift.up <| by decide +kernel
private def batch2180607_2 : PLift (childSlice13 (accepts 7) c2180607 2 2) := PLift.up <| by decide +kernel
private def batch2180607_4 : PLift (childSlice13 (accepts 7) c2180607 4 2) := PLift.up <| by decide +kernel
private def closed2180607 : PLift (accepts 8 n2180607 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch2180607_0.down
  apply suffixOfSlice13 batch2180607_2.down
  apply suffixOfSlice13 batch2180607_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch94809_0 : PLift (childSlice13 (accepts 8) c94809 0 1) := PLift.up <| sliceOne13 (x := n1801371) (by decide +kernel) closed1801371.down
private def batch94809_1 : PLift (childSlice13 (accepts 8) c94809 1 1) := PLift.up <| by decide +kernel
private def batch94809_2 : PLift (childSlice13 (accepts 8) c94809 2 1) := PLift.up <| sliceOne13 (x := n2180607) (by decide +kernel) closed2180607.down
private def batch94809_3 : PLift (childSlice13 (accepts 8) c94809 3 2) := PLift.up <| by decide +kernel
private def batch94809_5 : PLift (childSlice13 (accepts 8) c94809 5 1) := PLift.up <| by decide +kernel
private def closed94809 : PLift (accepts 9 n94809 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch94809_0.down
  apply suffixOfSlice13 batch94809_1.down
  apply suffixOfSlice13 batch94809_2.down
  apply suffixOfSlice13 batch94809_3.down
  apply suffixOfSlice13 batch94809_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n105963 : KernelNode13 := ⟨[(3,1),(11,1),(13,2),(19,1)],105963,175680,0,primeAtlas.drop 6⟩
private abbrev c105963 := children 7 n105963
private def n2437149 : KernelNode13 := ⟨[(3,1),(11,1),(13,2),(19,1),(23,1)],2437149,4216320,42,primeAtlas.drop 7⟩
private abbrev c2437149 := children 6 n2437149
private def batch2437149_0 : PLift (childSlice13 (accepts 7) c2437149 0 2) := PLift.up <| by decide +kernel
private def batch2437149_2 : PLift (childSlice13 (accepts 7) c2437149 2 3) := PLift.up <| by decide +kernel
private def closed2437149 : PLift (accepts 8 n2437149 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch2437149_0.down
  apply suffixOfSlice13 batch2437149_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch105963_0 : PLift (childSlice13 (accepts 8) c105963 0 1) := PLift.up <| sliceOne13 (x := n2437149) (by decide +kernel) closed2437149.down
private def batch105963_1 : PLift (childSlice13 (accepts 8) c105963 1 3) := PLift.up <| by decide +kernel
private def closed105963 : PLift (accepts 9 n105963 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch105963_0.down
  apply suffixOfSlice13 batch105963_1.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch5577_0 : PLift (childSlice13 (accepts 9) c5577 0 1) := PLift.up <| sliceOne13 (x := n94809) (by decide +kernel) closed94809.down
private def batch5577_1 : PLift (childSlice13 (accepts 9) c5577 1 1) := PLift.up <| by decide +kernel
private def batch5577_2 : PLift (childSlice13 (accepts 9) c5577 2 1) := PLift.up <| sliceOne13 (x := n105963) (by decide +kernel) closed105963.down
private def batch5577_3 : PLift (childSlice13 (accepts 9) c5577 3 2) := PLift.up <| by decide +kernel
private def closed5577 : PLift (accepts 10 n5577 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch5577_0.down
  apply suffixOfSlice13 batch5577_1.down
  apply suffixOfSlice13 batch5577_2.down
  apply suffixOfSlice13 batch5577_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n561 : KernelNode13 := ⟨[(3,1),(11,1),(17,1)],561,864,0,primeAtlas.drop 5⟩
private abbrev c561 := children 8 n561
private def n10659 : KernelNode13 := ⟨[(3,1),(11,1),(17,1),(19,1)],10659,17280,0,primeAtlas.drop 6⟩
private abbrev c10659 := children 7 n10659
private def n245157 : KernelNode13 := ⟨[(3,1),(11,1),(17,1),(19,1),(23,1)],245157,414720,50,primeAtlas.drop 7⟩
private abbrev c245157 := children 6 n245157
private def n7109553 : KernelNode13 := ⟨[(3,1),(11,1),(17,1),(19,1),(23,1),(29,1)],7109553,12441600,50,primeAtlas.drop 8⟩
private abbrev c7109553 := children 5 n7109553
private def batch7109553_0 : PLift (childSlice13 (accepts 6) c7109553 0 4) := PLift.up <| by decide +kernel
private def batch7109553_4 : PLift (childSlice13 (accepts 6) c7109553 4 2) := PLift.up <| by decide +kernel
private def closed7109553 : PLift (accepts 7 n7109553 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch7109553_0.down
  apply suffixOfSlice13 batch7109553_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch245157_0 : PLift (childSlice13 (accepts 7) c245157 0 1) := PLift.up <| sliceOne13 (x := n7109553) (by decide +kernel) closed7109553.down
private def batch245157_1 : PLift (childSlice13 (accepts 7) c245157 1 2) := PLift.up <| by decide +kernel
private def batch245157_3 : PLift (childSlice13 (accepts 7) c245157 3 1) := PLift.up <| by decide +kernel
private def closed245157 : PLift (accepts 8 n245157 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch245157_0.down
  apply suffixOfSlice13 batch245157_1.down
  apply suffixOfSlice13 batch245157_3.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch10659_0 : PLift (childSlice13 (accepts 8) c10659 0 1) := PLift.up <| sliceOne13 (x := n245157) (by decide +kernel) closed245157.down
private def batch10659_1 : PLift (childSlice13 (accepts 8) c10659 1 1) := PLift.up <| by decide +kernel
private def batch10659_2 : PLift (childSlice13 (accepts 8) c10659 2 2) := PLift.up <| by decide +kernel
private def closed10659 : PLift (accepts 9 n10659 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch10659_0.down
  apply suffixOfSlice13 batch10659_1.down
  apply suffixOfSlice13 batch10659_2.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def batch561_0 : PLift (childSlice13 (accepts 9) c561 0 1) := PLift.up <| sliceOne13 (x := n10659) (by decide +kernel) closed10659.down
private def batch561_1 : PLift (childSlice13 (accepts 9) c561 1 1) := PLift.up <| by decide +kernel
private def batch561_2 : PLift (childSlice13 (accepts 9) c561 2 3) := PLift.up <| by decide +kernel
private def closed561 : PLift (accepts 10 n561 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch561_0.down
  apply suffixOfSlice13 batch561_1.down
  apply suffixOfSlice13 batch561_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch33_0 : PLift (childSlice13 (accepts 10) c33 0 1) := PLift.up <| sliceOne13 (x := n429) (by decide +kernel) closed429.down
private def batch33_1 : PLift (childSlice13 (accepts 10) c33 1 1) := PLift.up <| sliceOne13 (x := n5577) (by decide +kernel) closed5577.down
private def batch33_2 : PLift (childSlice13 (accepts 10) c33 2 1) := PLift.up <| by decide +kernel
private def batch33_3 : PLift (childSlice13 (accepts 10) c33 3 1) := PLift.up <| sliceOne13 (x := n561) (by decide +kernel) closed561.down
private def batch33_4 : PLift (childSlice13 (accepts 10) c33 4 1) := PLift.up <| by decide +kernel
private def batch33_5 : PLift (childSlice13 (accepts 10) c33 5 1) := PLift.up <| by decide +kernel
private def closed33 : PLift (accepts 11 n33 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch33_0.down
  apply suffixOfSlice13 batch33_1.down
  apply suffixOfSlice13 batch33_2.down
  apply suffixOfSlice13 batch33_3.down
  apply suffixOfSlice13 batch33_4.down
  apply suffixOfSlice13 batch33_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n363 : KernelNode13 := ⟨[(3,1),(11,2)],363,532,0,primeAtlas.drop 3⟩
private abbrev c363 := children 9 n363
private def n4719 : KernelNode13 := ⟨[(3,1),(11,2),(13,1)],4719,7448,0,primeAtlas.drop 4⟩
private abbrev c4719 := children 8 n4719
private def n80223 : KernelNode13 := ⟨[(3,1),(11,2),(13,1),(17,1)],80223,134064,0,primeAtlas.drop 5⟩
private abbrev c80223 := children 7 n80223
private def n1845129 : KernelNode13 := ⟨[(3,1),(11,2),(13,1),(17,1),(23,1)],1845129,3217536,23,primeAtlas.drop 7⟩
private abbrev c1845129 := children 6 n1845129
private def n53508741 : KernelNode13 := ⟨[(3,1),(11,2),(13,1),(17,1),(23,1),(29,1)],53508741,96526080,23,primeAtlas.drop 8⟩
private abbrev c53508741 := children 5 n53508741
private def batch53508741_0 : PLift (childSlice13 (accepts 6) c53508741 0 2) := PLift.up <| by decide +kernel
private def batch53508741_2 : PLift (childSlice13 (accepts 6) c53508741 2 5) := PLift.up <| by decide +kernel
private def closed53508741 : PLift (accepts 7 n53508741 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 5) (by decide +kernel)
  apply suffixOfSlice13 batch53508741_0.down
  apply suffixOfSlice13 batch53508741_2.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def batch1845129_0 : PLift (childSlice13 (accepts 7) c1845129 0 1) := PLift.up <| sliceOne13 (x := n53508741) (by decide +kernel) closed53508741.down
private def batch1845129_1 : PLift (childSlice13 (accepts 7) c1845129 1 3) := PLift.up <| by decide +kernel
private def batch1845129_4 : PLift (childSlice13 (accepts 7) c1845129 4 2) := PLift.up <| by decide +kernel
private def closed1845129 : PLift (accepts 8 n1845129 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch1845129_0.down
  apply suffixOfSlice13 batch1845129_1.down
  apply suffixOfSlice13 batch1845129_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch80223_0 : PLift (childSlice13 (accepts 8) c80223 0 2) := PLift.up <| by decide +kernel
private def batch80223_2 : PLift (childSlice13 (accepts 8) c80223 2 1) := PLift.up <| sliceOne13 (x := n1845129) (by decide +kernel) closed1845129.down
private def batch80223_3 : PLift (childSlice13 (accepts 8) c80223 3 2) := PLift.up <| by decide +kernel
private def batch80223_5 : PLift (childSlice13 (accepts 8) c80223 5 1) := PLift.up <| by decide +kernel
private def closed80223 : PLift (accepts 9 n80223 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch80223_0.down
  apply suffixOfSlice13 batch80223_2.down
  apply suffixOfSlice13 batch80223_3.down
  apply suffixOfSlice13 batch80223_5.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch4719_0 : PLift (childSlice13 (accepts 9) c4719 0 1) := PLift.up <| sliceOne13 (x := n80223) (by decide +kernel) closed80223.down
private def batch4719_1 : PLift (childSlice13 (accepts 9) c4719 1 2) := PLift.up <| by decide +kernel
private def batch4719_3 : PLift (childSlice13 (accepts 9) c4719 3 1) := PLift.up <| by decide +kernel
private def batch4719_4 : PLift (childSlice13 (accepts 9) c4719 4 1) := PLift.up <| by decide +kernel
private def closed4719 : PLift (accepts 10 n4719 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch4719_0.down
  apply suffixOfSlice13 batch4719_1.down
  apply suffixOfSlice13 batch4719_3.down
  apply suffixOfSlice13 batch4719_4.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch363_0 : PLift (childSlice13 (accepts 10) c363 0 1) := PLift.up <| sliceOne13 (x := n4719) (by decide +kernel) closed4719.down
private def batch363_1 : PLift (childSlice13 (accepts 10) c363 1 1) := PLift.up <| by decide +kernel
private def batch363_2 : PLift (childSlice13 (accepts 10) c363 2 1) := PLift.up <| by decide +kernel
private def batch363_3 : PLift (childSlice13 (accepts 10) c363 3 1) := PLift.up <| by decide +kernel
private def batch363_4 : PLift (childSlice13 (accepts 10) c363 4 2) := PLift.up <| by decide +kernel
private def closed363 : PLift (accepts 11 n363 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch363_0.down
  apply suffixOfSlice13 batch363_1.down
  apply suffixOfSlice13 batch363_2.down
  apply suffixOfSlice13 batch363_3.down
  apply suffixOfSlice13 batch363_4.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n3993 : KernelNode13 := ⟨[(3,1),(11,3)],3993,5856,0,primeAtlas.drop 3⟩
private abbrev c3993 := children 9 n3993
private def batch3993_0 : PLift (childSlice13 (accepts 10) c3993 0 1) := PLift.up <| by decide +kernel
private def batch3993_1 : PLift (childSlice13 (accepts 10) c3993 1 1) := PLift.up <| by decide +kernel
private def batch3993_2 : PLift (childSlice13 (accepts 10) c3993 2 1) := PLift.up <| by decide +kernel
private def batch3993_3 : PLift (childSlice13 (accepts 10) c3993 3 1) := PLift.up <| by decide +kernel
private def closed3993 : PLift (accepts 11 n3993 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch3993_0.down
  apply suffixOfSlice13 batch3993_1.down
  apply suffixOfSlice13 batch3993_2.down
  apply suffixOfSlice13 batch3993_3.down
  exact suffixEnd13 (i := 4) (by decide +kernel)

private def n39 : KernelNode13 := ⟨[(3,1),(13,1)],39,56,0,primeAtlas.drop 4⟩
private abbrev c39 := children 9 n39
private def n663 : KernelNode13 := ⟨[(3,1),(13,1),(17,1)],663,1008,0,primeAtlas.drop 5⟩
private abbrev c663 := children 8 n663
private def n12597 : KernelNode13 := ⟨[(3,1),(13,1),(17,1),(19,1)],12597,20160,0,primeAtlas.drop 6⟩
private abbrev c12597 := children 7 n12597
private def batch12597_0 : PLift (childSlice13 (accepts 8) c12597 0 1) := PLift.up <| by decide +kernel
private def batch12597_1 : PLift (childSlice13 (accepts 8) c12597 1 1) := PLift.up <| by decide +kernel
private def closed12597 : PLift (accepts 9 n12597 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch12597_0.down
  apply suffixOfSlice13 batch12597_1.down
  exact suffixEnd13 (i := 2) (by decide +kernel)

private def batch663_0 : PLift (childSlice13 (accepts 9) c663 0 1) := PLift.up <| sliceOne13 (x := n12597) (by decide +kernel) closed12597.down
private def batch663_1 : PLift (childSlice13 (accepts 9) c663 1 2) := PLift.up <| by decide +kernel
private def closed663 : PLift (accepts 10 n663 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch663_0.down
  apply suffixOfSlice13 batch663_1.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def batch39_0 : PLift (childSlice13 (accepts 10) c39 0 1) := PLift.up <| sliceOne13 (x := n663) (by decide +kernel) closed663.down
private def batch39_1 : PLift (childSlice13 (accepts 10) c39 1 1) := PLift.up <| by decide +kernel
private def batch39_2 : PLift (childSlice13 (accepts 10) c39 2 1) := PLift.up <| by decide +kernel
private def closed39 : PLift (accepts 11 n39 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch39_0.down
  apply suffixOfSlice13 batch39_1.down
  apply suffixOfSlice13 batch39_2.down
  exact suffixEnd13 (i := 3) (by decide +kernel)

private def n507 : KernelNode13 := ⟨[(3,1),(13,2)],507,732,0,primeAtlas.drop 4⟩
private abbrev c507 := children 9 n507
private def batch507_0 : PLift (childSlice13 (accepts 10) c507 0 1) := PLift.up <| by decide +kernel
private def batch507_1 : PLift (childSlice13 (accepts 10) c507 1 1) := PLift.up <| by decide +kernel
private def closed507 : PLift (accepts 11 n507 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch507_0.down
  apply suffixOfSlice13 batch507_1.down
  exact suffixEnd13 (i := 2) (by decide +kernel)

private def batch3_0 : PLift (childSlice13 (accepts 11) c3 0 1) := PLift.up <| sliceOne13 (x := n15) (by decide +kernel) closed15.down
private def batch3_1 : PLift (childSlice13 (accepts 11) c3 1 1) := PLift.up <| sliceOne13 (x := n75) (by decide +kernel) closed75.down
private def batch3_2 : PLift (childSlice13 (accepts 11) c3 2 1) := PLift.up <| sliceOne13 (x := n375) (by decide +kernel) closed375.down
private def batch3_3 : PLift (childSlice13 (accepts 11) c3 3 1) := PLift.up <| sliceOne13 (x := n1875) (by decide +kernel) closed1875.down
private def batch3_4 : PLift (childSlice13 (accepts 11) c3 4 1) := PLift.up <| by decide +kernel
private def batch3_5 : PLift (childSlice13 (accepts 11) c3 5 1) := PLift.up <| by decide +kernel
private def batch3_6 : PLift (childSlice13 (accepts 11) c3 6 2) := PLift.up <| by decide +kernel
private def batch3_8 : PLift (childSlice13 (accepts 11) c3 8 1) := PLift.up <| sliceOne13 (x := n21) (by decide +kernel) closed21.down
private def batch3_9 : PLift (childSlice13 (accepts 11) c3 9 1) := PLift.up <| sliceOne13 (x := n147) (by decide +kernel) closed147.down
private def batch3_10 : PLift (childSlice13 (accepts 11) c3 10 1) := PLift.up <| sliceOne13 (x := n1029) (by decide +kernel) closed1029.down
private def batch3_11 : PLift (childSlice13 (accepts 11) c3 11 1) := PLift.up <| by decide +kernel
private def batch3_12 : PLift (childSlice13 (accepts 11) c3 12 1) := PLift.up <| by decide +kernel
private def batch3_13 : PLift (childSlice13 (accepts 11) c3 13 1) := PLift.up <| sliceOne13 (x := n33) (by decide +kernel) closed33.down
private def batch3_14 : PLift (childSlice13 (accepts 11) c3 14 1) := PLift.up <| sliceOne13 (x := n363) (by decide +kernel) closed363.down
private def batch3_15 : PLift (childSlice13 (accepts 11) c3 15 1) := PLift.up <| sliceOne13 (x := n3993) (by decide +kernel) closed3993.down
private def batch3_16 : PLift (childSlice13 (accepts 11) c3 16 1) := PLift.up <| by decide +kernel
private def batch3_17 : PLift (childSlice13 (accepts 11) c3 17 1) := PLift.up <| sliceOne13 (x := n39) (by decide +kernel) closed39.down
private def batch3_18 : PLift (childSlice13 (accepts 11) c3 18 1) := PLift.up <| sliceOne13 (x := n507) (by decide +kernel) closed507.down
private def batch3_19 : PLift (childSlice13 (accepts 11) c3 19 1) := PLift.up <| by decide +kernel
private def closed3 : PLift (accepts 12 n3 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 10) (by decide +kernel)
  apply suffixOfSlice13 batch3_0.down
  apply suffixOfSlice13 batch3_1.down
  apply suffixOfSlice13 batch3_2.down
  apply suffixOfSlice13 batch3_3.down
  apply suffixOfSlice13 batch3_4.down
  apply suffixOfSlice13 batch3_5.down
  apply suffixOfSlice13 batch3_6.down
  apply suffixOfSlice13 batch3_8.down
  apply suffixOfSlice13 batch3_9.down
  apply suffixOfSlice13 batch3_10.down
  apply suffixOfSlice13 batch3_11.down
  apply suffixOfSlice13 batch3_12.down
  apply suffixOfSlice13 batch3_13.down
  apply suffixOfSlice13 batch3_14.down
  apply suffixOfSlice13 batch3_15.down
  apply suffixOfSlice13 batch3_16.down
  apply suffixOfSlice13 batch3_17.down
  apply suffixOfSlice13 batch3_18.down
  apply suffixOfSlice13 batch3_19.down
  exact suffixEnd13 (i := 20) (by decide +kernel)

lemma row1 : rootRow13 S A R 1 = true := closed3.down

private def n9 : KernelNode13 := ⟨[(3,2)],9,13,0,primeAtlas.drop 0⟩
private abbrev c9 := children 10 n9
private def n45 : KernelNode13 := ⟨[(3,2),(5,1)],45,78,0,primeAtlas.drop 1⟩
private abbrev c45 := children 9 n45
private def n585 : KernelNode13 := ⟨[(3,2),(5,1),(13,1)],585,1092,0,primeAtlas.drop 4⟩
private abbrev c585 := children 8 n585
private def batch585_0 : PLift (childSlice13 (accepts 9) c585 0 12) := PLift.up <| by decide +kernel
private def batch585_12 : PLift (childSlice13 (accepts 9) c585 12 2) := PLift.up <| by decide +kernel
private def closed585 : PLift (accepts 10 n585 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch585_0.down
  apply suffixOfSlice13 batch585_12.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def batch45_0 : PLift (childSlice13 (accepts 10) c45 0 1) := PLift.up <| by decide +kernel
private def batch45_1 : PLift (childSlice13 (accepts 10) c45 1 1) := PLift.up <| by decide +kernel
private def batch45_2 : PLift (childSlice13 (accepts 10) c45 2 3) := PLift.up <| by decide +kernel
private def batch45_5 : PLift (childSlice13 (accepts 10) c45 5 1) := PLift.up <| sliceOne13 (x := n585) (by decide +kernel) closed585.down
private def batch45_6 : PLift (childSlice13 (accepts 10) c45 6 2) := PLift.up <| by decide +kernel
private def batch45_8 : PLift (childSlice13 (accepts 10) c45 8 1) := PLift.up <| by decide +kernel
private def batch45_9 : PLift (childSlice13 (accepts 10) c45 9 2) := PLift.up <| by decide +kernel
private def batch45_11 : PLift (childSlice13 (accepts 10) c45 11 2) := PLift.up <| by decide +kernel
private def batch45_13 : PLift (childSlice13 (accepts 10) c45 13 3) := PLift.up <| by decide +kernel
private def batch45_16 : PLift (childSlice13 (accepts 10) c45 16 2) := PLift.up <| by decide +kernel
private def closed45 : PLift (accepts 11 n45 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch45_0.down
  apply suffixOfSlice13 batch45_1.down
  apply suffixOfSlice13 batch45_2.down
  apply suffixOfSlice13 batch45_5.down
  apply suffixOfSlice13 batch45_6.down
  apply suffixOfSlice13 batch45_8.down
  apply suffixOfSlice13 batch45_9.down
  apply suffixOfSlice13 batch45_11.down
  apply suffixOfSlice13 batch45_13.down
  apply suffixOfSlice13 batch45_16.down
  exact suffixEnd13 (i := 18) (by decide +kernel)

private def n225 : KernelNode13 := ⟨[(3,2),(5,2)],225,403,0,primeAtlas.drop 1⟩
private abbrev c225 := children 9 n225
private def batch225_0 : PLift (childSlice13 (accepts 10) c225 0 7) := PLift.up <| by decide +kernel
private def batch225_7 : PLift (childSlice13 (accepts 10) c225 7 2) := PLift.up <| by decide +kernel
private def batch225_9 : PLift (childSlice13 (accepts 10) c225 9 4) := PLift.up <| by decide +kernel
private def closed225 : PLift (accepts 11 n225 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch225_0.down
  apply suffixOfSlice13 batch225_7.down
  apply suffixOfSlice13 batch225_9.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def n63 : KernelNode13 := ⟨[(3,2),(7,1)],63,104,0,primeAtlas.drop 2⟩
private abbrev c63 := children 9 n63
private def n693 : KernelNode13 := ⟨[(3,2),(7,1),(11,1)],693,1248,0,primeAtlas.drop 3⟩
private abbrev c693 := children 8 n693
private def batch693_0 : PLift (childSlice13 (accepts 9) c693 0 12) := PLift.up <| by decide +kernel
private def batch693_12 : PLift (childSlice13 (accepts 9) c693 12 6) := PLift.up <| by decide +kernel
private def closed693 : PLift (accepts 10 n693 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch693_0.down
  apply suffixOfSlice13 batch693_12.down
  exact suffixEnd13 (i := 18) (by decide +kernel)

private def n819 : KernelNode13 := ⟨[(3,2),(7,1),(13,1)],819,1456,0,primeAtlas.drop 4⟩
private abbrev c819 := children 8 n819
private def batch819_0 : PLift (childSlice13 (accepts 9) c819 0 12) := PLift.up <| by decide +kernel
private def batch819_12 : PLift (childSlice13 (accepts 9) c819 12 1) := PLift.up <| by decide +kernel
private def closed819 : PLift (accepts 10 n819 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch819_0.down
  apply suffixOfSlice13 batch819_12.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def batch63_0 : PLift (childSlice13 (accepts 10) c63 0 1) := PLift.up <| sliceOne13 (x := n693) (by decide +kernel) closed693.down
private def batch63_1 : PLift (childSlice13 (accepts 10) c63 1 1) := PLift.up <| by decide +kernel
private def batch63_2 : PLift (childSlice13 (accepts 10) c63 2 2) := PLift.up <| by decide +kernel
private def batch63_4 : PLift (childSlice13 (accepts 10) c63 4 1) := PLift.up <| sliceOne13 (x := n819) (by decide +kernel) closed819.down
private def batch63_5 : PLift (childSlice13 (accepts 10) c63 5 2) := PLift.up <| by decide +kernel
private def batch63_7 : PLift (childSlice13 (accepts 10) c63 7 1) := PLift.up <| by decide +kernel
private def batch63_8 : PLift (childSlice13 (accepts 10) c63 8 2) := PLift.up <| by decide +kernel
private def batch63_10 : PLift (childSlice13 (accepts 10) c63 10 3) := PLift.up <| by decide +kernel
private def batch63_13 : PLift (childSlice13 (accepts 10) c63 13 1) := PLift.up <| by decide +kernel
private def closed63 : PLift (accepts 11 n63 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch63_0.down
  apply suffixOfSlice13 batch63_1.down
  apply suffixOfSlice13 batch63_2.down
  apply suffixOfSlice13 batch63_4.down
  apply suffixOfSlice13 batch63_5.down
  apply suffixOfSlice13 batch63_7.down
  apply suffixOfSlice13 batch63_8.down
  apply suffixOfSlice13 batch63_10.down
  apply suffixOfSlice13 batch63_13.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def n441 : KernelNode13 := ⟨[(3,2),(7,2)],441,741,0,primeAtlas.drop 2⟩
private abbrev c441 := children 9 n441
private def batch441_0 : PLift (childSlice13 (accepts 10) c441 0 1) := PLift.up <| by decide +kernel
private def batch441_1 : PLift (childSlice13 (accepts 10) c441 1 2) := PLift.up <| by decide +kernel
private def batch441_3 : PLift (childSlice13 (accepts 10) c441 3 2) := PLift.up <| by decide +kernel
private def batch441_5 : PLift (childSlice13 (accepts 10) c441 5 3) := PLift.up <| by decide +kernel
private def batch441_8 : PLift (childSlice13 (accepts 10) c441 8 1) := PLift.up <| by decide +kernel
private def closed441 : PLift (accepts 11 n441 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch441_0.down
  apply suffixOfSlice13 batch441_1.down
  apply suffixOfSlice13 batch441_3.down
  apply suffixOfSlice13 batch441_5.down
  apply suffixOfSlice13 batch441_8.down
  exact suffixEnd13 (i := 9) (by decide +kernel)

private def n3087 : KernelNode13 := ⟨[(3,2),(7,3)],3087,5200,0,primeAtlas.drop 2⟩
private abbrev c3087 := children 9 n3087
private def batch3087_0 : PLift (childSlice13 (accepts 10) c3087 0 2) := PLift.up <| by decide +kernel
private def batch3087_2 : PLift (childSlice13 (accepts 10) c3087 2 4) := PLift.up <| by decide +kernel
private def closed3087 : PLift (accepts 11 n3087 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch3087_0.down
  apply suffixOfSlice13 batch3087_2.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def n99 : KernelNode13 := ⟨[(3,2),(11,1)],99,156,0,primeAtlas.drop 3⟩
private abbrev c99 := children 9 n99
private def n1287 : KernelNode13 := ⟨[(3,2),(11,1),(13,1)],1287,2184,0,primeAtlas.drop 4⟩
private abbrev c1287 := children 8 n1287
private def batch1287_0 : PLift (childSlice13 (accepts 9) c1287 0 9) := PLift.up <| by decide +kernel
private def batch1287_9 : PLift (childSlice13 (accepts 9) c1287 9 2) := PLift.up <| by decide +kernel
private def closed1287 : PLift (accepts 10 n1287 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch1287_0.down
  apply suffixOfSlice13 batch1287_9.down
  exact suffixEnd13 (i := 11) (by decide +kernel)

private def n1881 : KernelNode13 := ⟨[(3,2),(11,1),(19,1)],1881,3120,0,primeAtlas.drop 6⟩
private abbrev c1881 := children 8 n1881
private def n43263 : KernelNode13 := ⟨[(3,2),(11,1),(19,1),(23,1)],43263,74880,75,primeAtlas.drop 7⟩
private abbrev c43263 := children 7 n43263
private def n1254627 : KernelNode13 := ⟨[(3,2),(11,1),(19,1),(23,1),(29,1)],1254627,2246400,75,primeAtlas.drop 8⟩
private abbrev c1254627 := children 6 n1254627
private def batch1254627_0 : PLift (childSlice13 (accepts 7) c1254627 0 5) := PLift.up <| by decide +kernel
private def batch1254627_5 : PLift (childSlice13 (accepts 7) c1254627 5 3) := PLift.up <| by decide +kernel
private def closed1254627 : PLift (accepts 8 n1254627 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 6) (by decide +kernel)
  apply suffixOfSlice13 batch1254627_0.down
  apply suffixOfSlice13 batch1254627_5.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def batch43263_0 : PLift (childSlice13 (accepts 8) c43263 0 1) := PLift.up <| sliceOne13 (x := n1254627) (by decide +kernel) closed1254627.down
private def batch43263_1 : PLift (childSlice13 (accepts 8) c43263 1 1) := PLift.up <| by decide +kernel
private def batch43263_2 : PLift (childSlice13 (accepts 8) c43263 2 1) := PLift.up <| by decide +kernel
private def batch43263_3 : PLift (childSlice13 (accepts 8) c43263 3 3) := PLift.up <| by decide +kernel
private def closed43263 : PLift (accepts 9 n43263 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 7) (by decide +kernel)
  apply suffixOfSlice13 batch43263_0.down
  apply suffixOfSlice13 batch43263_1.down
  apply suffixOfSlice13 batch43263_2.down
  apply suffixOfSlice13 batch43263_3.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch1881_0 : PLift (childSlice13 (accepts 9) c1881 0 1) := PLift.up <| sliceOne13 (x := n43263) (by decide +kernel) closed43263.down
private def batch1881_1 : PLift (childSlice13 (accepts 9) c1881 1 1) := PLift.up <| by decide +kernel
private def batch1881_2 : PLift (childSlice13 (accepts 9) c1881 2 1) := PLift.up <| by decide +kernel
private def batch1881_3 : PLift (childSlice13 (accepts 9) c1881 3 2) := PLift.up <| by decide +kernel
private def closed1881 : PLift (accepts 10 n1881 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch1881_0.down
  apply suffixOfSlice13 batch1881_1.down
  apply suffixOfSlice13 batch1881_2.down
  apply suffixOfSlice13 batch1881_3.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n2277 : KernelNode13 := ⟨[(3,2),(11,1),(23,1)],2277,3744,0,primeAtlas.drop 7⟩
private abbrev c2277 := children 8 n2277
private def batch2277_0 : PLift (childSlice13 (accepts 9) c2277 0 1) := PLift.up <| by decide +kernel
private def batch2277_1 : PLift (childSlice13 (accepts 9) c2277 1 1) := PLift.up <| by decide +kernel
private def closed2277 : PLift (accepts 10 n2277 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 8) (by decide +kernel)
  apply suffixOfSlice13 batch2277_0.down
  apply suffixOfSlice13 batch2277_1.down
  exact suffixEnd13 (i := 2) (by decide +kernel)

private def batch99_0 : PLift (childSlice13 (accepts 10) c99 0 1) := PLift.up <| sliceOne13 (x := n1287) (by decide +kernel) closed1287.down
private def batch99_1 : PLift (childSlice13 (accepts 10) c99 1 2) := PLift.up <| by decide +kernel
private def batch99_3 : PLift (childSlice13 (accepts 10) c99 3 2) := PLift.up <| by decide +kernel
private def batch99_5 : PLift (childSlice13 (accepts 10) c99 5 1) := PLift.up <| sliceOne13 (x := n1881) (by decide +kernel) closed1881.down
private def batch99_6 : PLift (childSlice13 (accepts 10) c99 6 1) := PLift.up <| by decide +kernel
private def batch99_7 : PLift (childSlice13 (accepts 10) c99 7 1) := PLift.up <| sliceOne13 (x := n2277) (by decide +kernel) closed2277.down
private def batch99_8 : PLift (childSlice13 (accepts 10) c99 8 1) := PLift.up <| by decide +kernel
private def closed99 : PLift (accepts 11 n99 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch99_0.down
  apply suffixOfSlice13 batch99_1.down
  apply suffixOfSlice13 batch99_3.down
  apply suffixOfSlice13 batch99_5.down
  apply suffixOfSlice13 batch99_6.down
  apply suffixOfSlice13 batch99_7.down
  apply suffixOfSlice13 batch99_8.down
  exact suffixEnd13 (i := 9) (by decide +kernel)

private def n1089 : KernelNode13 := ⟨[(3,2),(11,2)],1089,1729,0,primeAtlas.drop 3⟩
private abbrev c1089 := children 9 n1089
private def batch1089_0 : PLift (childSlice13 (accepts 10) c1089 0 2) := PLift.up <| by decide +kernel
private def batch1089_2 : PLift (childSlice13 (accepts 10) c1089 2 3) := PLift.up <| by decide +kernel
private def closed1089 : PLift (accepts 11 n1089 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch1089_0.down
  apply suffixOfSlice13 batch1089_2.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def n117 : KernelNode13 := ⟨[(3,2),(13,1)],117,182,0,primeAtlas.drop 4⟩
private abbrev c117 := children 9 n117
private def batch117_0 : PLift (childSlice13 (accepts 10) c117 0 2) := PLift.up <| by decide +kernel
private def batch117_2 : PLift (childSlice13 (accepts 10) c117 2 2) := PLift.up <| by decide +kernel
private def batch117_4 : PLift (childSlice13 (accepts 10) c117 4 1) := PLift.up <| by decide +kernel
private def closed117 : PLift (accepts 11 n117 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch117_0.down
  apply suffixOfSlice13 batch117_2.down
  apply suffixOfSlice13 batch117_4.down
  exact suffixEnd13 (i := 5) (by decide +kernel)

private def batch9_0 : PLift (childSlice13 (accepts 11) c9 0 1) := PLift.up <| sliceOne13 (x := n45) (by decide +kernel) closed45.down
private def batch9_1 : PLift (childSlice13 (accepts 11) c9 1 1) := PLift.up <| sliceOne13 (x := n225) (by decide +kernel) closed225.down
private def batch9_2 : PLift (childSlice13 (accepts 11) c9 2 1) := PLift.up <| by decide +kernel
private def batch9_3 : PLift (childSlice13 (accepts 11) c9 3 4) := PLift.up <| by decide +kernel
private def batch9_7 : PLift (childSlice13 (accepts 11) c9 7 1) := PLift.up <| sliceOne13 (x := n63) (by decide +kernel) closed63.down
private def batch9_8 : PLift (childSlice13 (accepts 11) c9 8 1) := PLift.up <| sliceOne13 (x := n441) (by decide +kernel) closed441.down
private def batch9_9 : PLift (childSlice13 (accepts 11) c9 9 1) := PLift.up <| sliceOne13 (x := n3087) (by decide +kernel) closed3087.down
private def batch9_10 : PLift (childSlice13 (accepts 11) c9 10 1) := PLift.up <| by decide +kernel
private def batch9_11 : PLift (childSlice13 (accepts 11) c9 11 1) := PLift.up <| by decide +kernel
private def batch9_12 : PLift (childSlice13 (accepts 11) c9 12 1) := PLift.up <| sliceOne13 (x := n99) (by decide +kernel) closed99.down
private def batch9_13 : PLift (childSlice13 (accepts 11) c9 13 1) := PLift.up <| sliceOne13 (x := n1089) (by decide +kernel) closed1089.down
private def batch9_14 : PLift (childSlice13 (accepts 11) c9 14 1) := PLift.up <| by decide +kernel
private def batch9_15 : PLift (childSlice13 (accepts 11) c9 15 1) := PLift.up <| sliceOne13 (x := n117) (by decide +kernel) closed117.down
private def batch9_16 : PLift (childSlice13 (accepts 11) c9 16 1) := PLift.up <| by decide +kernel
private def batch9_17 : PLift (childSlice13 (accepts 11) c9 17 1) := PLift.up <| by decide +kernel
private def batch9_18 : PLift (childSlice13 (accepts 11) c9 18 2) := PLift.up <| by decide +kernel
private def closed9 : PLift (accepts 12 n9 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 10) (by decide +kernel)
  apply suffixOfSlice13 batch9_0.down
  apply suffixOfSlice13 batch9_1.down
  apply suffixOfSlice13 batch9_2.down
  apply suffixOfSlice13 batch9_3.down
  apply suffixOfSlice13 batch9_7.down
  apply suffixOfSlice13 batch9_8.down
  apply suffixOfSlice13 batch9_9.down
  apply suffixOfSlice13 batch9_10.down
  apply suffixOfSlice13 batch9_11.down
  apply suffixOfSlice13 batch9_12.down
  apply suffixOfSlice13 batch9_13.down
  apply suffixOfSlice13 batch9_14.down
  apply suffixOfSlice13 batch9_15.down
  apply suffixOfSlice13 batch9_16.down
  apply suffixOfSlice13 batch9_17.down
  apply suffixOfSlice13 batch9_18.down
  exact suffixEnd13 (i := 20) (by decide +kernel)

lemma row2 : rootRow13 S A R 2 = true := closed9.down

private def n27 : KernelNode13 := ⟨[(3,3)],27,40,0,primeAtlas.drop 0⟩
private abbrev c27 := children 10 n27
private def n135 : KernelNode13 := ⟨[(3,3),(5,1)],135,240,0,primeAtlas.drop 1⟩
private abbrev c135 := children 9 n135
private def batch135_0 : PLift (childSlice13 (accepts 10) c135 0 5) := PLift.up <| by decide +kernel
private def batch135_5 : PLift (childSlice13 (accepts 10) c135 5 3) := PLift.up <| by decide +kernel
private def batch135_8 : PLift (childSlice13 (accepts 10) c135 8 3) := PLift.up <| by decide +kernel
private def batch135_11 : PLift (childSlice13 (accepts 10) c135 11 3) := PLift.up <| by decide +kernel
private def closed135 : PLift (accepts 11 n135 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch135_0.down
  apply suffixOfSlice13 batch135_5.down
  apply suffixOfSlice13 batch135_8.down
  apply suffixOfSlice13 batch135_11.down
  exact suffixEnd13 (i := 14) (by decide +kernel)

private def n189 : KernelNode13 := ⟨[(3,3),(7,1)],189,320,0,primeAtlas.drop 2⟩
private abbrev c189 := children 9 n189
private def batch189_0 : PLift (childSlice13 (accepts 10) c189 0 1) := PLift.up <| by decide +kernel
private def batch189_1 : PLift (childSlice13 (accepts 10) c189 1 3) := PLift.up <| by decide +kernel
private def batch189_4 : PLift (childSlice13 (accepts 10) c189 4 1) := PLift.up <| by decide +kernel
private def batch189_5 : PLift (childSlice13 (accepts 10) c189 5 2) := PLift.up <| by decide +kernel
private def batch189_7 : PLift (childSlice13 (accepts 10) c189 7 2) := PLift.up <| by decide +kernel
private def batch189_9 : PLift (childSlice13 (accepts 10) c189 9 3) := PLift.up <| by decide +kernel
private def batch189_12 : PLift (childSlice13 (accepts 10) c189 12 1) := PLift.up <| by decide +kernel
private def closed189 : PLift (accepts 11 n189 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch189_0.down
  apply suffixOfSlice13 batch189_1.down
  apply suffixOfSlice13 batch189_4.down
  apply suffixOfSlice13 batch189_5.down
  apply suffixOfSlice13 batch189_7.down
  apply suffixOfSlice13 batch189_9.down
  apply suffixOfSlice13 batch189_12.down
  exact suffixEnd13 (i := 13) (by decide +kernel)

private def n1323 : KernelNode13 := ⟨[(3,3),(7,2)],1323,2280,0,primeAtlas.drop 2⟩
private abbrev c1323 := children 9 n1323
private def batch1323_0 : PLift (childSlice13 (accepts 10) c1323 0 3) := PLift.up <| by decide +kernel
private def batch1323_3 : PLift (childSlice13 (accepts 10) c1323 3 2) := PLift.up <| by decide +kernel
private def batch1323_5 : PLift (childSlice13 (accepts 10) c1323 5 2) := PLift.up <| by decide +kernel
private def closed1323 : PLift (accepts 11 n1323 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch1323_0.down
  apply suffixOfSlice13 batch1323_3.down
  apply suffixOfSlice13 batch1323_5.down
  exact suffixEnd13 (i := 7) (by decide +kernel)

private def n297 : KernelNode13 := ⟨[(3,3),(11,1)],297,480,0,primeAtlas.drop 3⟩
private abbrev c297 := children 9 n297
private def batch297_0 : PLift (childSlice13 (accepts 10) c297 0 1) := PLift.up <| by decide +kernel
private def batch297_1 : PLift (childSlice13 (accepts 10) c297 1 2) := PLift.up <| by decide +kernel
private def batch297_3 : PLift (childSlice13 (accepts 10) c297 3 3) := PLift.up <| by decide +kernel
private def batch297_6 : PLift (childSlice13 (accepts 10) c297 6 2) := PLift.up <| by decide +kernel
private def closed297 : PLift (accepts 11 n297 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch297_0.down
  apply suffixOfSlice13 batch297_1.down
  apply suffixOfSlice13 batch297_3.down
  apply suffixOfSlice13 batch297_6.down
  exact suffixEnd13 (i := 8) (by decide +kernel)

private def batch27_0 : PLift (childSlice13 (accepts 11) c27 0 1) := PLift.up <| sliceOne13 (x := n135) (by decide +kernel) closed135.down
private def batch27_1 : PLift (childSlice13 (accepts 11) c27 1 2) := PLift.up <| by decide +kernel
private def batch27_3 : PLift (childSlice13 (accepts 11) c27 3 4) := PLift.up <| by decide +kernel
private def batch27_7 : PLift (childSlice13 (accepts 11) c27 7 1) := PLift.up <| sliceOne13 (x := n189) (by decide +kernel) closed189.down
private def batch27_8 : PLift (childSlice13 (accepts 11) c27 8 1) := PLift.up <| sliceOne13 (x := n1323) (by decide +kernel) closed1323.down
private def batch27_9 : PLift (childSlice13 (accepts 11) c27 9 1) := PLift.up <| by decide +kernel
private def batch27_10 : PLift (childSlice13 (accepts 11) c27 10 1) := PLift.up <| by decide +kernel
private def batch27_11 : PLift (childSlice13 (accepts 11) c27 11 1) := PLift.up <| sliceOne13 (x := n297) (by decide +kernel) closed297.down
private def batch27_12 : PLift (childSlice13 (accepts 11) c27 12 1) := PLift.up <| by decide +kernel
private def batch27_13 : PLift (childSlice13 (accepts 11) c27 13 1) := PLift.up <| by decide +kernel
private def batch27_14 : PLift (childSlice13 (accepts 11) c27 14 1) := PLift.up <| by decide +kernel
private def batch27_15 : PLift (childSlice13 (accepts 11) c27 15 2) := PLift.up <| by decide +kernel
private def batch27_17 : PLift (childSlice13 (accepts 11) c27 17 1) := PLift.up <| by decide +kernel
private def closed27 : PLift (accepts 12 n27 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 10) (by decide +kernel)
  apply suffixOfSlice13 batch27_0.down
  apply suffixOfSlice13 batch27_1.down
  apply suffixOfSlice13 batch27_3.down
  apply suffixOfSlice13 batch27_7.down
  apply suffixOfSlice13 batch27_8.down
  apply suffixOfSlice13 batch27_9.down
  apply suffixOfSlice13 batch27_10.down
  apply suffixOfSlice13 batch27_11.down
  apply suffixOfSlice13 batch27_12.down
  apply suffixOfSlice13 batch27_13.down
  apply suffixOfSlice13 batch27_14.down
  apply suffixOfSlice13 batch27_15.down
  apply suffixOfSlice13 batch27_17.down
  exact suffixEnd13 (i := 18) (by decide +kernel)

lemma row3 : rootRow13 S A R 3 = true := closed27.down

private def n81 : KernelNode13 := ⟨[(3,4)],81,121,0,primeAtlas.drop 0⟩
private abbrev c81 := children 10 n81
private def n405 : KernelNode13 := ⟨[(3,4),(5,1)],405,726,0,primeAtlas.drop 1⟩
private abbrev c405 := children 9 n405
private def batch405_0 : PLift (childSlice13 (accepts 10) c405 0 6) := PLift.up <| by decide +kernel
private def batch405_6 : PLift (childSlice13 (accepts 10) c405 6 3) := PLift.up <| by decide +kernel
private def batch405_9 : PLift (childSlice13 (accepts 10) c405 9 1) := PLift.up <| by decide +kernel
private def closed405 : PLift (accepts 11 n405 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch405_0.down
  apply suffixOfSlice13 batch405_6.down
  apply suffixOfSlice13 batch405_9.down
  exact suffixEnd13 (i := 10) (by decide +kernel)

private def n567 : KernelNode13 := ⟨[(3,4),(7,1)],567,968,0,primeAtlas.drop 2⟩
private abbrev c567 := children 9 n567
private def batch567_0 : PLift (childSlice13 (accepts 10) c567 0 2) := PLift.up <| by decide +kernel
private def batch567_2 : PLift (childSlice13 (accepts 10) c567 2 2) := PLift.up <| by decide +kernel
private def batch567_4 : PLift (childSlice13 (accepts 10) c567 4 3) := PLift.up <| by decide +kernel
private def batch567_7 : PLift (childSlice13 (accepts 10) c567 7 2) := PLift.up <| by decide +kernel
private def closed567 : PLift (accepts 11 n567 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch567_0.down
  apply suffixOfSlice13 batch567_2.down
  apply suffixOfSlice13 batch567_4.down
  apply suffixOfSlice13 batch567_7.down
  exact suffixEnd13 (i := 9) (by decide +kernel)

private def n891 : KernelNode13 := ⟨[(3,4),(11,1)],891,1452,0,primeAtlas.drop 3⟩
private abbrev c891 := children 9 n891
private def batch891_0 : PLift (childSlice13 (accepts 10) c891 0 2) := PLift.up <| by decide +kernel
private def batch891_2 : PLift (childSlice13 (accepts 10) c891 2 4) := PLift.up <| by decide +kernel
private def closed891 : PLift (accepts 11 n891 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 9) (by decide +kernel)
  apply suffixOfSlice13 batch891_0.down
  apply suffixOfSlice13 batch891_2.down
  exact suffixEnd13 (i := 6) (by decide +kernel)

private def batch81_0 : PLift (childSlice13 (accepts 11) c81 0 1) := PLift.up <| sliceOne13 (x := n405) (by decide +kernel) closed405.down
private def batch81_1 : PLift (childSlice13 (accepts 11) c81 1 5) := PLift.up <| by decide +kernel
private def batch81_6 : PLift (childSlice13 (accepts 11) c81 6 1) := PLift.up <| sliceOne13 (x := n567) (by decide +kernel) closed567.down
private def batch81_7 : PLift (childSlice13 (accepts 11) c81 7 1) := PLift.up <| by decide +kernel
private def batch81_8 : PLift (childSlice13 (accepts 11) c81 8 2) := PLift.up <| by decide +kernel
private def batch81_10 : PLift (childSlice13 (accepts 11) c81 10 1) := PLift.up <| sliceOne13 (x := n891) (by decide +kernel) closed891.down
private def batch81_11 : PLift (childSlice13 (accepts 11) c81 11 1) := PLift.up <| by decide +kernel
private def batch81_12 : PLift (childSlice13 (accepts 11) c81 12 1) := PLift.up <| by decide +kernel
private def batch81_13 : PLift (childSlice13 (accepts 11) c81 13 2) := PLift.up <| by decide +kernel
private def closed81 : PLift (accepts 12 n81 = true) := PLift.up <| by
  apply nodeOfSuffix13 (r := 10) (by decide +kernel)
  apply suffixOfSlice13 batch81_0.down
  apply suffixOfSlice13 batch81_1.down
  apply suffixOfSlice13 batch81_6.down
  apply suffixOfSlice13 batch81_7.down
  apply suffixOfSlice13 batch81_8.down
  apply suffixOfSlice13 batch81_10.down
  apply suffixOfSlice13 batch81_11.down
  apply suffixOfSlice13 batch81_12.down
  apply suffixOfSlice13 batch81_13.down
  exact suffixEnd13 (i := 15) (by decide +kernel)

lemma row4 : rootRow13 S A R 4 = true := closed81.down

lemma row5 : rootRow13 S A R 5 = true := by decide +kernel

lemma row6 : rootRow13 S A R 6 = true := by decide +kernel

lemma row7 : rootRow13 S A R 7 = true := by decide +kernel

lemma row8 : rootRow13 S A R 8 = true := by decide +kernel

lemma row9 : rootRow13 S A R 9 = true := by decide +kernel

lemma row10 : rootRow13 S A R 10 = true := by decide +kernel

lemma row11 : rootRow13 S A R 11 = true := by decide +kernel

end

end OMA.WeirdThirteen.KernelRootPrimitive


namespace OMA.WeirdThirteen.KernelRootPrimitive
open OMA.WeirdSeven OMA.WeirdSeven.H3
lemma kernelRootTable13 : RootTable13 (fullParity13 prefixBits) initialSeedExtra repairExtra := by
  intro e lo hi
  interval_cases e
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
end OMA.WeirdThirteen.KernelRootPrimitive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H4 := by
  exact OMA.WeirdThirteen.rootActual13 OMA.WeirdThirteen.fullParity13_prefix
    (OMA.WeirdThirteen.stepSoundOfLookups OMA.WeirdThirteen.initialSeedExtra_sound
      OMA.WeirdThirteen.repairExtra_sound) OMA.WeirdThirteen.KernelRootPrimitive.kernelRootTable13
