import OMAStatements.S_oeis_a332784

/-!
# Equally spaced multiset permutations

Seiichi Manyama's conjecture in OEIS A332784 compares labeled progressions
of lengths n and n+1. This proof was developed by the three by14 research
chats. Researcher 2 proved the exceptional count and the Fourier covering
lemma. Researcher 1 proved the height induction and width transfer.
Researcher 3 tested the affine correspondence and proved the final band laws.

An ordinary tile with spacing d starts at qm+r, where r<d. At row q the
height is constant along this tile's entire residue class. Adding the tile
raises that height by d. For each integer k the map x ↦ x−k H(x) remains
injective. Applying this with k=d forces flatness at each sampled point.
The Fourier covering lemma then advances the lower height bound to the next
row. Conservation at each row gives the same tiling at either width, with
the initial position changed from qm+r to qw+r. The exceptional family at
width n contributes the remaining (n−1)! labelings.
-/

namespace A332784Exceptional
open Finset
open OMA.S_oeis_a332784

/-- The geometric sum over the progression and its next omitted point is zero. -/
theorem progression_sum {n s d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (n+1))
    (hd : 0 < d) (hdn : d ≤ n) :
    (∑ j ∈ range n, z^(s+j*d)) = -z^(s+n*d) := by
  have hne : z^d ≠ 1 := by
    intro h
    have := Nat.le_of_dvd hd ((hz.pow_eq_one_iff_dvd d).mp h)
    omega
  have hp : (z^d)^(n+1) = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hsum : (∑ j ∈ range (n+1), (z^d)^j) = 0 := by
    have hh := geom_sum_mul (z^d) (n+1)
    rw [hp, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)
  have he : (∑ j ∈ range (n+1), z^(s+j*d)) = 0 := by
    simp_rw [pow_add, Nat.mul_comm _ d, pow_mul]
    rw [← mul_sum, hsum, mul_zero]
  rw [sum_range_succ] at he
  linear_combination he

theorem whole_sum {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : IsPrimitiveRoot z (n+1)) :
    (∑ j ∈ range (n*n), z^j) = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have he : (2+k)*(2+k) = ((2+k+1)*(k+1))+1 := by ring
  rw [he, sum_range_succ, pow_mul, hz.pow_eq_one, one_pow, add_eq_right]
  have hg := geom_sum_mul z ((2+k+1)*(k+1))
  rw [pow_mul, hz.pow_eq_one, one_pow, sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (hz.ne_one (by omega)))

theorem each_unit_eq_one {α : Type*} (I : Finset α) (u : α → ℂ)
    (hu : ∀ i ∈ I, ‖u i‖ = 1) (hs : (∑ i ∈ I, u i) = (I.card : ℂ)) :
    ∀ i ∈ I, u i = 1 := by
  have hr := congrArg Complex.re hs
  simp only [Complex.re_sum, Complex.natCast_re] at hr
  have hz : (∑ i ∈ I, (1 - (u i).re)) = (0 : ℝ) := by
    rw [sum_sub_distrib, hr]; simp
  have hle (i) (hi : i ∈ I) : 0 ≤ 1 - (u i).re := by
    have h := Complex.re_le_norm (u i)
    rw [hu i hi] at h
    linarith
  intro i hi
  have he := (sum_eq_zero_iff_of_nonneg hle).mp hz i hi
  have hre : (u i).re = 1 := by linarith
  have hh := Complex.sq_norm (u i)
  rw [hu i hi, Complex.normSq_apply, hre] at hh
  apply Complex.ext <;> simp [hre]
  nlinarith [sq_nonneg (u i).im]

/-- A witnessing family in the desk definition gives a bijective enumeration of positions. -/
def position {c n : ℕ} {b s : Fin n → ℕ}
    (h : ∀ v, ∀ j < c, s v + j * (b v+1) < c*n) (x : Fin n × Fin c) : Fin (c*n) :=
  ⟨s x.1 + x.2.val * (b x.1+1), h x.1 _ x.2.isLt⟩

theorem position_bijective {c n : ℕ} {w : Fin (c*n) → Fin n} {b s : Fin n → ℕ}
    (h : ∀ v, ∀ j < c, s v + j*(b v+1) < c*n)
    (hw : ∀ v i, w i = v ↔ ∃ j < c, i.val = s v + j*(b v+1)) :
    Function.Bijective (position h) := by
  have hlabel (v : Fin n) (j : Fin c) : w (position h (v,j)) = v :=
    (hw _ _).mpr ⟨j.val,j.isLt,rfl⟩
  constructor
  · rintro ⟨v,j⟩ ⟨v',j'⟩ he
    have hv : v = v' := (hlabel v j).symm.trans ((congrArg w he).trans (hlabel v' j'))
    subst v'
    have he' := congrArg Fin.val he
    change s v + j.val*(b v+1) = s v + j'.val*(b v+1) at he'
    have hj : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel he'))
    subst j'; rfl
  · intro i
    obtain ⟨j,hj,he⟩ := (hw (w i) i).mp rfl
    exact ⟨(w i,⟨j,hj⟩),Fin.ext he.symm⟩

theorem sum_positions {c n : ℕ} {w : Fin (c*n) → Fin n} {b s : Fin n → ℕ}
    (h : ∀ v, ∀ j < c, s v + j*(b v+1) < c*n)
    (hw : ∀ v i, w i = v ↔ ∃ j < c, i.val = s v + j*(b v+1)) (z : ℂ) :
    (∑ v, ∑ j ∈ range c, z^(s v+j*(b v+1))) = ∑ i ∈ range (c*n), z^i := by
  have he := Fintype.sum_bijective (position h) (position_bijective h hw)
    (fun x : Fin n × Fin c => z^(s x.1+x.2.val*(b x.1+1)))
    (fun i : Fin (c*n) => z^i.val) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at he
  have conv (v : Fin n) := Fin.sum_univ_eq_sum_range (fun j : ℕ => z^(s v+j*(b v+1))) c
  simpa only [conv, Fin.sum_univ_eq_sum_range] using he

/-- All starts of non-diagonal progressions represent their spacing modulo n+1. -/
theorem start_congruence {n : ℕ} (hn : 2 ≤ n) {w : Fin (n*n) → Fin n}
    {b s : Fin n → ℕ} (h : ∀ v, ∀ j < n, s v + j*(b v+1) < n*n)
    (hw : ∀ v i, w i = v ↔ ∃ j < n, i.val = s v + j*(b v+1))
    (diag : Fin n) (hstart : s diag = 0) (hstep : b diag = n)
    (hsmall : ∀ v, v ≠ diag → b v < n) :
    ∀ v, v ≠ diag → s v ≡ (b v + 1) [MOD n+1] := by
  classical
  let z := Complex.exp (2 * Real.pi * Complex.I / (n+1 : ℕ))
  have hz : IsPrimitiveRoot z (n+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  let u (v : Fin n) := z^(s v + n * (b v+1))
  let I := univ.erase diag
  have hsum := sum_positions h hw z
  rw [whole_sum hn hz, ← sum_erase_add _ _ (mem_univ diag)] at hsum
  have hdiag : (∑ j ∈ range n, z^(s diag+j*(b diag+1))) = (n : ℂ) := by
    simp [hstart,hstep,Nat.mul_comm _ (n+1),pow_mul,hz.pow_eq_one]
  rw [hdiag] at hsum
  have hothers : (∑ v ∈ I, ∑ j ∈ range n, z^(s v+j*(b v+1))) = -(∑ v ∈ I, u v) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro v hv
    have hb := hsmall v (mem_erase.mp hv).1
    exact progression_sum hz (by omega) (by omega)
  change (∑ v ∈ I, ∑ j ∈ range n, z^(s v+j*(b v+1))) + n = 1 at hsum
  rw [hothers] at hsum
  have hcard : I.card + 1 = n := by simp [I]; omega
  have hc : ((I.card : ℕ) : ℂ) + 1 = n := by exact_mod_cast hcard
  have husum : (∑ v ∈ I, u v) = I.card := by linear_combination -hsum - hc
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  intro v hne
  have hu := each_unit_eq_one I u (fun i _ => by simp [u,norm_pow,hnorm]) husum v (mem_erase.mpr ⟨hne,mem_univ _⟩)
  have hd := (hz.pow_eq_one_iff_dvd _).mp hu
  apply Nat.ModEq.add_right_cancel' (n*(b v+1))
  rw [show b v+1+n*(b v+1)=(b v+1)*(n+1) by ring]
  exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm

/-- Word determined by a permutation of the off-diagonal blocks; n=m+1. -/
def blockWord {m : ℕ} (e : Equiv.Perm (Fin m)) (i : Fin ((m+1)*(m+1))) : Fin (m+1) :=
  if i.val % (m+2) = 0 then 0 else
    if h : i.val / (m+2) < m then (e ⟨_,h⟩).succ else 0

theorem block_position_lt {m : ℕ} (r : Fin m) {j : ℕ} (hj : j < m+1) :
    r.val*(m+2)+1+j < (m+1)*(m+1) := by
  have h := Nat.mul_le_mul_right (m+2) (show r.val+1 ≤ m from r.isLt)
  nlinarith

theorem blockWord_on {m : ℕ} (e : Equiv.Perm (Fin m)) (r : Fin m)
    {j : ℕ} (hj : j < m+1) :
    blockWord e ⟨r.val*(m+2)+1+j, block_position_lt r hj⟩ = (e r).succ := by
  have hre : (r.val*(m+2)+1+j) % (m+2) = 1+j := by
    rw [Nat.add_assoc, Nat.mul_comm r.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hquo : (r.val*(m+2)+1+j) / (m+2) = r.val := by
    rw [Nat.add_assoc, Nat.mul_comm r.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  simp [blockWord,hre,hquo,r.isLt]

theorem blockWord_injective (m : ℕ) :
    Function.Injective (@blockWord m) := by
  intro e f h
  ext r
  have hh := congrFun h ⟨r.val*(m+2)+1+0,block_position_lt r (j:=0) (by omega)⟩
  rw [blockWord_on e r (Nat.zero_lt_succ m),blockWord_on f r (Nat.zero_lt_succ m)] at hh
  exact congrArg Fin.val (Fin.succ_injective _ hh)

theorem blockWord_count (m : ℕ) :
    (Set.range (@blockWord m)).ncard = m.factorial := by
  rw [Set.ncard_range_of_injective (blockWord_injective m)]
  simp [Nat.card_eq_fintype_card,Fintype.card_perm]


theorem step_bound {n : ℕ} (hn : 2 ≤ n) {s d : ℕ}
    (h : ∀ j < n, s + j*d < n*n) : d ≤ n+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := h (k+1) (by omega)
  by_contra! large
  have hmul := Nat.mul_le_mul_left (k+1) (show 2+k+2 ≤ d by omega)
  nlinarith

theorem maximal_start {n : ℕ} (hn : 2 ≤ n) {s : ℕ}
    (h : ∀ j < n, s + j*(n+1) < n*n) : s = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have he := h (k+1) (by omega)
  nlinarith

theorem label_at {n : ℕ} {w : Fin (n*n) → Fin n} {b s : Fin n → ℕ}
    (h : ∀ v, ∀ j < n, s v + j*(b v+1) < n*n)
    (hw : ∀ v i, w i = v ↔ ∃ j < n, i.val = s v + j*(b v+1))
    (v : Fin n) (j : ℕ) (hj : j < n) :
    w ⟨s v+j*(b v+1),h v j hj⟩ = v :=
  (hw _ _).mpr ⟨j,hj,rfl⟩

theorem classify_exceptional {n : ℕ} (hn : 2 ≤ n) {w : Fin (n*n) → Fin n}
    {b s : Fin n → ℕ} (h : ∀ v, ∀ j < n, s v + j*(b v+1) < n*n)
    (hw : ∀ v i, w i = v ↔ ∃ j < n, i.val = s v + j*(b v+1))
    (diag : Fin n) (hmax : b diag = n) : ∀ v, v ≠ diag →
      b v = 0 ∧ s v ≡ 1 [MOD n+1] := by
  have hs0 : s diag = 0 := maximal_start hn (by simpa [hmax] using h diag)
  have hsLt (v : Fin n) : s v < n*n := by simpa using h v 0 (by omega)
  have atstart (v : Fin n) : w ⟨s v,hsLt v⟩ = v :=
    (hw _ _).mpr ⟨0,by omega,by simp⟩
  have hsmall (v : Fin n) (hne : v ≠ diag) : b v < n := by
    have hb := step_bound hn (h v)
    by_contra! hn'
    have he : b v = n := by omega
    have hs := maximal_start hn (by simpa [he] using h v)
    exact hne ((atstart v).symm.trans ((congrArg w (Fin.ext (hs.trans hs0.symm))).trans (atstart diag)))
  have hm := start_congruence hn h hw diag hs0 hmax hsmall
  have all : ∀ k, ∀ v : Fin n, s v = k → v ≠ diag → b v = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hsk hne
      by_contra hbad
      have hmod := hm v hne
      have hbn := hsmall v hne
      have hres : s v % (n+1) = b v+1 := by
        simpa [Nat.ModEq,Nat.mod_eq_of_lt (show b v+1 < n+1 by omega)] using hmod
      have hd_le : b v+1 ≤ s v := hres ▸ Nat.mod_le _ _
      let t := s v - b v
      have htt : t < s v := by dsimp [t]; omega
      have hadd : t + b v = s v := by dsimp [t]; omega
      have ht1 : t ≡ 1 [MOD n+1] := by
        apply Nat.ModEq.add_right_cancel' (b v)
        simpa [hadd,Nat.add_comm 1] using hmod
      let i : Fin (n*n) := ⟨t,htt.trans (hsLt v)⟩
      let u := w i
      obtain ⟨j,hj,heo⟩ := (hw u i).mp rfl
      change t = s u + j*(b u+1) at heo
      have hune : u ≠ diag := by
        intro hed
        rw [hed,hs0,hmax,zero_add] at heo
        have hm0 : t % (n+1) = 0 := by simp [heo]
        change t % (n+1) = 1 % (n+1) at ht1
        rw [Nat.mod_eq_of_lt (by omega : 1 < n+1)] at ht1
        omega
      have hsu : s u < k := by omega
      have hu0 := ih (s u) hsu u rfl hune
      have hsu1 : s u ≡ 1 [MOD n+1] := by simpa [hu0] using hm u hune
      simp [hu0] at heo
      have hj0 : j ≡ 0 [MOD n+1] := by
        apply hsu1.add_left_cancel
        simpa [← heo] using ht1
      have hjz : j = 0 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : j < n+1)] using hj0
      have hsu_eq : t = s u := by simpa [hjz] using heo
      have hc : w ⟨s v,hsLt v⟩ = u := (hw _ _).mpr
        ⟨b v,hbn,by change s v = s u + b v*(b u+1); simp [hu0,← hsu_eq,hadd]⟩
      have heuv := (atstart v).symm.trans hc
      exact hbad (heuv ▸ hu0)
  intro v hne
  have hv := all (s v) v rfl hne
  exact ⟨hv,by simpa [hv] using hm v hne⟩


theorem diagonal_position_lt {m j : ℕ} (hj : j < m+1) :
    j*(m+2) < (m+1)*(m+1) := by
  have h := Nat.mul_le_mul_right (m+2) (show j ≤ m by omega)
  nlinarith

theorem coordinates {m : ℕ} (i : Fin ((m+1)*(m+1))) :
    (∃ j < m+1, i.val = j*(m+2)) ∨
      ∃ r : Fin m, ∃ j < m+1, i.val = r.val*(m+2)+1+j := by
  have he := Nat.mod_add_div i.val (m+2)
  rw [Nat.mul_comm (m+2)] at he
  have hr := Nat.mod_lt i.val (by omega : 0 < m+2)
  have hlim : i.val < m*(m+2)+1 := by
    rw [show m*(m+2)+1=(m+1)*(m+1) by ring]; exact i.isLt
  by_cases hzero : i.val % (m+2) = 0
  · left
    refine ⟨i.val/(m+2), (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_, by omega⟩
    nlinarith
  · right
    have hq : i.val/(m+2) < m := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      by_contra! hge
      have heq : i.val = m*(m+2) := by omega
      simp [heq] at hzero
    exact ⟨⟨_,hq⟩,i.val%(m+2)-1,by omega,by dsimp; omega⟩

theorem blockWord_diagonal {m : ℕ} (e : Equiv.Perm (Fin m)) {j : ℕ} (hj : j < m+1) :
    blockWord e ⟨j*(m+2),diagonal_position_lt hj⟩ = 0 := by simp [blockWord]

theorem blockWord_zero_iff {m : ℕ} (e : Equiv.Perm (Fin m)) (i : Fin ((m+1)*(m+1))) :
    blockWord e i = 0 ↔ ∃ j < m+1, i.val = j*(m+2) := by
  constructor
  · intro hw
    rcases coordinates i with hd | ⟨r,j,hj,he⟩
    · exact hd
    · have hi : i = ⟨_,block_position_lt r hj⟩ := Fin.ext he
      rw [hi,blockWord_on e r hj] at hw
      exact False.elim (Fin.succ_ne_zero _ hw)
  · rintro ⟨j,hj,he⟩
    exact (congrArg (blockWord e) (Fin.ext he : i = ⟨_,diagonal_position_lt hj⟩)).trans
      (blockWord_diagonal e hj)

theorem blockWord_succ_iff {m : ℕ} (e : Equiv.Perm (Fin m)) (r : Fin m)
    (i : Fin ((m+1)*(m+1))) :
    blockWord e i = (e r).succ ↔ ∃ j < m+1, i.val = r.val*(m+2)+1+j := by
  constructor
  · intro hw
    rcases coordinates i with hd | ⟨r',j,hj,he⟩
    · exact False.elim (Fin.succ_ne_zero _ (hw.symm.trans ((blockWord_zero_iff e i).mpr hd)))
    · have hi : i = ⟨_,block_position_lt r' hj⟩ := Fin.ext he
      rw [hi,blockWord_on e r' hj] at hw
      have heq := e.injective (Fin.succ_injective _ hw)
      subst r'; exact ⟨j,hj,he⟩
  · rintro ⟨j,hj,he⟩
    exact (congrArg (blockWord e) (Fin.ext he : i = ⟨_,block_position_lt r hj⟩)).trans
      (blockWord_on e r hj)

/-- Desk-good words with a witness attaining the maximal gap at label zero. -/
def Exceptional (m : ℕ) (w : Fin ((m+1)*(m+1)) → Fin (m+1)) : Prop :=
  ∃ b : Fin (m+1) → ℕ, Antitone b ∧ b 0 = m+1 ∧ ∀ v, ∃ s : ℕ,
    (∀ j < m+1, s+j*(b v+1) < (m+1)*(m+1)) ∧
    ∀ i, w i = v ↔ ∃ j < m+1, i.val = s+j*(b v+1)

theorem blockWord_exceptional {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Exceptional m (blockWord e) := by
  let b (i : Fin (m+1)) := if i = 0 then m+1 else 0
  refine ⟨b,?_,by simp [b],?_⟩
  · intro i j hij
    by_cases h : j = 0
    · have hi : i = 0 := le_antisymm (h ▸ hij) (Fin.zero_le _)
      simp [b,h,hi]
    · simp [b,h]
  · intro v
    refine Fin.cases ?_ (fun a => ?_) v
    · refine ⟨0, ?_, ?_⟩
      · intro j hj
        simpa [b] using diagonal_position_lt hj
      · intro i
        simpa [b] using blockWord_zero_iff e i
    · let r := e.symm a
      refine ⟨r.val*(m+2)+1, ?_, ?_⟩
      · intro j hj
        simpa [b] using block_position_lt r hj
      · intro i
        simpa [r,b] using blockWord_succ_iff e r i

theorem exceptional_good {m : ℕ} {w : Fin ((m+1)*(m+1)) → Fin (m+1)}
    (he : Exceptional m w) : Good (m+1) (m+1) w := by
  obtain ⟨b,ha,_,hw⟩ := he
  exact ⟨b,ha,hw⟩

theorem exceptional_eq_range {m : ℕ} (hm : 1 ≤ m) :
    {w | Exceptional m w} = Set.range (@blockWord m) := by
  classical
  ext w
  constructor
  · rintro ⟨b,_,hb,hdata⟩
    choose s h hw using hdata
    have hn : 2 ≤ m+1 := by omega
    have hs0 : s 0 = 0 := maximal_start hn (by simpa [hb] using h 0)
    have hc := classify_exceptional hn h hw 0 hb
    let root (r : Fin m) : Fin ((m+1)*(m+1)) :=
      ⟨r.val*(m+2)+1+0,block_position_lt r (by omega : 0 < m+1)⟩
    let letter (r : Fin m) := w (root r)
    have firstmod (r : Fin m) : (root r).val % (m+2) = 1 := by
      dsimp [root]; rw [Nat.mul_comm r.val,Nat.mul_add_mod]; apply Nat.mod_eq_of_lt; omega
    have hnon (r : Fin m) : letter r ≠ 0 := by
      intro hzero
      obtain ⟨j,_,hj⟩ := (hw 0 (root r)).mp hzero
      rw [hs0,hb,zero_add] at hj
      have hx := firstmod r
      rw [hj,Nat.mul_mod_left] at hx
      omega
    have rowStart (r : Fin m) : s (letter r) = (root r).val := by
      obtain ⟨j,hj,hsj⟩ := (hw _ (root r)).mp rfl
      obtain ⟨hgap,hres⟩ := hc (letter r) (hnon r)
      change (root r).val = s (letter r) + j*(b (letter r)+1) at hsj
      simp [hgap] at hsj
      have hfirst : (root r).val ≡ 1 [MOD m+2] := by
        change _ = 1 % (m+2); rw [firstmod,Nat.mod_eq_of_lt (by omega)]
      have hj0 : j ≡ 0 [MOD m+2] := by
        apply hres.add_left_cancel
        simpa [← hsj] using hfirst
      have he : j = 0 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : j < m+2)] using hj0
      omega
    let label (r : Fin m) : Fin m := (letter r).pred (hnon r)
    have hlabel (r : Fin m) : (label r).succ = letter r := Fin.succ_pred _ _
    have hinj : Function.Injective label := by
      intro r t he
      have he' : letter r = letter t := (hlabel r).symm.trans ((congrArg Fin.succ he).trans (hlabel t))
      have hr := (rowStart r).symm.trans ((congrArg s he').trans (rowStart t))
      change r.val*(m+2)+1+0 = t.val*(m+2)+1+0 at hr
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < m+2) (by omega))
    let e : Equiv.Perm (Fin m) := Equiv.ofBijective label (Finite.injective_iff_bijective.mp hinj)
    refine ⟨e,?_⟩
    ext i
    rcases coordinates i with ⟨j,hj,he⟩ | ⟨r,j,hj,he⟩
    · have h1 := (blockWord_zero_iff e i).mpr ⟨j,hj,he⟩
      have h2 := (hw 0 i).mpr ⟨j,hj,by simpa [hs0,hb] using he⟩
      simp [h1,h2]
    · have h1 := (blockWord_succ_iff e r i).mpr ⟨j,hj,he⟩
      have h2 : w i = letter r := (hw _ _).mpr
        ⟨j,hj,by simpa [rowStart r,root,(hc _ (hnon r)).1] using he⟩
      rw [h1,h2]
      exact congrArg Fin.val (hlabel r)
  · rintro ⟨e,rfl⟩
    exact blockWord_exceptional e

theorem exceptional_count {m : ℕ} (hm : 1 ≤ m) :
    Set.ncard {w | Exceptional m w} = m.factorial := by
  rw [exceptional_eq_range hm,blockWord_count]


/-- The same witnesses as Good, with every spacing at most n. -/
def Ordinary (c n : ℕ) (w : Fin (c*n) → Fin n) : Prop :=
  ∃ b : Fin n → ℕ, Antitone b ∧ (∀ v, b v < n) ∧ ∀ v, ∃ s : ℕ,
    (∀ j < c, s+j*(b v+1) < c*n) ∧
    ∀ i, w i = v ↔ ∃ j < c, i.val = s+j*(b v+1)

theorem ordinary_good {c n : ℕ} {w : Fin (c*n) → Fin n} :
    Ordinary c n w → Good c n w := fun ⟨b,ha,_,hw⟩ => ⟨b,ha,hw⟩

theorem good_split {m : ℕ} (hm : 1 ≤ m) (w : Fin ((m+1)*(m+1)) → Fin (m+1)) :
    Good (m+1) (m+1) w ↔ Ordinary (m+1) (m+1) w ∨ Exceptional m w := by
  constructor
  · rintro ⟨b,ha,hw⟩
    by_cases hsmall : ∀ v, b v < m+1
    · exact Or.inl ⟨b,ha,hsmall,hw⟩
    · push Not at hsmall
      obtain ⟨v,hv⟩ := hsmall
      obtain ⟨s,hp,_⟩ := hw 0
      have hb := step_bound (by omega : 2 ≤ m+1) hp
      have hmax := ha (Fin.zero_le v)
      exact Or.inr ⟨b,ha,by omega,hw⟩
  · exact fun h => h.elim ordinary_good exceptional_good

theorem long_ordinary {n : ℕ} (_hn : 2 ≤ n) (w : Fin ((n+1)*n) → Fin n) :
    Good (n+1) n w ↔ Ordinary (n+1) n w := by
  refine ⟨?_,ordinary_good⟩
  rintro ⟨b,ha,hw⟩
  refine ⟨b,ha,?_,hw⟩
  intro v
  obtain ⟨s,hp,_⟩ := hw v
  have he := hp n (by omega)
  by_contra! hlarge
  have hm := Nat.mul_le_mul_left n (show n+1 ≤ b v+1 by omega)
  nlinarith

theorem ordinary_disjoint_exceptional {m : ℕ} (hm : 1 ≤ m) :
    Disjoint {w | Ordinary (m+1) (m+1) w} {w | Exceptional m w} := by
  rw [exceptional_eq_range hm, Set.disjoint_left]
  rintro w ⟨b,_,hb,hw⟩ ⟨e,rfl⟩
  obtain ⟨s,_,hs⟩ := hw 0
  obtain ⟨j,_,hj⟩ := (hs ⟨0,by positivity⟩).mp (by simp [blockWord])
  change 0 = s+j*(b 0+1) at hj
  have hs0 : s = 0 := by omega
  obtain ⟨j,hjm,he⟩ := (hs _).mp (blockWord_diagonal e (j:=m) (by omega))
  change m*(m+2) = s + j*(b 0+1) at he
  have hx := Nat.mul_le_mul (show j ≤ m by omega) (show b 0+1 ≤ m+1 by have := hb 0; omega)
  nlinarith

theorem cnt_short_split {m : ℕ} (hm : 1 ≤ m) :
    cnt (m+1) (m+1) = Set.ncard {w | Ordinary (m+1) (m+1) w} + m.factorial := by
  have hs : {w | Good (m+1) (m+1) w} =
      {w | Ordinary (m+1) (m+1) w} ∪ {w | Exceptional m w} :=
    Set.ext (good_split hm)
  rw [cnt,hs,Set.ncard_union_eq (ordinary_disjoint_exceptional hm),exceptional_count hm]

theorem full_of_ordinary_counts (h : ∀ n : ℕ, 2 ≤ n →
    Set.ncard {w | Ordinary n n w} = Set.ncard {w | Ordinary (n+1) n w}) :
    ∀ n : ℕ, 2 ≤ n → a n = a332783 n + Nat.factorial (n-1) := by
  rintro (_|m) hn
  · omega
  · change cnt (m+1) (m+1) = cnt (m+1+1) (m+1) + _
    rw [cnt_short_split (by omega : 1 ≤ m), h (m+1) hn]
    have he : {w | Good (m+1+1) (m+1) w} = {w | Ordinary (m+1+1) (m+1) w} :=
      Set.ext (long_ordinary hn)
    simp [cnt,he]


end A332784Exceptional

namespace A332784Exceptional
open OMA.S_oeis_a332784

/-- A labeled ordinary tiling.  Each position is reached by exactly one occurrence. -/
structure OrdinaryTiling (c n : ℕ) where
  gap : Fin n → ℕ
  start : Fin n → ℕ
  sorted : Antitone gap
  small : ∀ v, gap v < n
  bounds : ∀ v, ∀ j < c, start v + j * (gap v + 1) < c*n
  covers : Function.Bijective (position bounds)

namespace OrdinaryTiling

theorem ext {c n : ℕ} {t u : OrdinaryTiling c n}
    (g : t.gap = u.gap) (s : t.start = u.start) : t=u := by
  cases t
  cases u
  cases g
  cases s
  rfl

noncomputable def cells {c n : ℕ} (t : OrdinaryTiling c n) :
    Fin n × Fin c ≃ Fin (c*n) := Equiv.ofBijective _ t.covers

noncomputable def word {c n : ℕ} (t : OrdinaryTiling c n) (i : Fin (c*n)) : Fin n :=
  (t.cells.symm i).1

theorem fiber {c n : ℕ} (t : OrdinaryTiling c n) (v : Fin n) (i : Fin (c*n)) :
    t.word i = v ↔ ∃ j < c, i.val = t.start v + j*(t.gap v+1) := by
  constructor
  · intro hv
    let x := t.cells.symm i
    have hi : t.cells x = i := t.cells.apply_symm_apply _
    have hp : t.start x.1 + x.2.val*(t.gap x.1+1) = i.val := congrArg Fin.val hi
    exact ⟨x.2,x.2.isLt,by simpa [show x.1 = v from hv] using hp.symm⟩
  · rintro ⟨j,hj,he⟩
    have hi : i = t.cells (v,⟨j,hj⟩) := Fin.ext he
    simp [word,hi]

theorem ordinary {c n : ℕ} (t : OrdinaryTiling c n) : Ordinary c n t.word :=
  ⟨t.gap,t.sorted,t.small,fun v => ⟨t.start v,t.bounds v,t.fiber v⟩⟩

/-- An actual labeled word determines its first position and its second position for each label. -/
theorem data_unique {c n : ℕ} (hc : 2 ≤ c) {w : Fin (c*n) → Fin n}
    {s b s' b' : Fin n → ℕ}
    (h : ∀ v, ∀ j < c, s v+j*(b v+1)<c*n)
    (h' : ∀ v, ∀ j < c, s' v+j*(b' v+1)<c*n)
    (f : ∀ v i, w i = v ↔ ∃ j < c, i.val = s v+j*(b v+1))
    (f' : ∀ v i, w i = v ↔ ∃ j < c, i.val = s' v+j*(b' v+1)) :
    s = s' ∧ b = b' := by
  have matchPos {S D T E : ℕ} (hS : ∀ j < c, S+j*(D+1)<c*n)
      {v : Fin n} (F : ∀ i, w i = v ↔ ∃ j < c, i.val = S+j*(D+1))
      (F' : ∀ i, w i = v ↔ ∃ j < c, i.val = T+j*(E+1))
      (j : ℕ) (hj : j < c) : ∃ k < c, S+j*(D+1) = T+k*(E+1) := by
    let i : Fin (c*n) := ⟨_,hS j hj⟩
    exact (F' i).mp ((F i).mpr ⟨j,hj,rfl⟩)
  have same : s = s' := by
    funext v
    obtain ⟨a,_,ha⟩ := matchPos (h v) (f v) (f' v) 0 (by omega)
    obtain ⟨a',_,ha'⟩ := matchPos (h' v) (f' v) (f v) 0 (by omega)
    simp at ha ha'
    omega
  refine ⟨same,?_⟩
  subst s'
  funext v
  have leStep {d e a : ℕ} (he : d+1 = a*(e+1)) : e ≤ d := by
    have hap : 0 < a := by
      by_contra! hx
      have ha : a = 0 := by omega
      simp [ha] at he
    have hh := Nat.mul_le_mul_right (e+1) (show 1 ≤ a from hap)
    omega
  obtain ⟨j,_,hj⟩ := matchPos (h v) (f v) (f' v) 1 (by omega)
  obtain ⟨j',_,hj'⟩ := matchPos (h' v) (f' v) (f v) 1 (by omega)
  exact le_antisymm (leStep (by simpa using hj')) (leStep (by simpa using hj))

theorem word_injective {c n : ℕ} (hc : 2 ≤ c) : Function.Injective (@word c n) := by
  intro t u he
  have hu : ∀ v i, t.word i = v ↔ ∃ j < c, i.val = u.start v+j*(u.gap v+1) := by
    intro v i; rw [he]; exact u.fiber v i
  obtain ⟨ss,gg⟩ := data_unique hc t.bounds u.bounds t.fiber hu
  exact OrdinaryTiling.ext gg ss

noncomputable def equivalence {c n : ℕ} (hc : 2 ≤ c) :
    OrdinaryTiling c n ≃ {w // Ordinary c n w} := by
  let F (t : OrdinaryTiling c n) : {w // Ordinary c n w} := ⟨t.word,t.ordinary⟩
  apply Equiv.ofBijective F
  constructor
  · intro t u he
    exact word_injective hc (congrArg Subtype.val he)
  · rintro ⟨w,b,ha,hsmall,hdata⟩
    have data := hdata
    choose s h hw using data
    let t : OrdinaryTiling c n := ⟨b,s,ha,hsmall,h,position_bijective h hw⟩
    refine ⟨t,Subtype.ext (funext fun i => ?_)⟩
    obtain ⟨j,hj,he⟩ := (hw (w i) i).mp rfl
    exact (t.fiber (w i) i).mpr ⟨j,hj,he⟩

end OrdinaryTiling

/-- A bijection of labeled tilings suffices for the whole desk target. -/
theorem full_of_tiling_equiv
    (e : ∀ n : ℕ, 2 ≤ n → Nonempty (OrdinaryTiling n n ≃ OrdinaryTiling (n+1) n)) :
    ∀ n : ℕ, 2 ≤ n → a n = a332783 n + Nat.factorial (n-1) := by
  apply full_of_ordinary_counts
  intro n hn
  obtain ⟨E⟩ := e n hn
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr ((OrdinaryTiling.equivalence hn).symm.trans
    (E.trans (OrdinaryTiling.equivalence (by omega))))


end A332784Exceptional

namespace BandTransfer

structure Tile where
  startBand : ℤ
  residue : ℤ
  step : ℤ

def Tile.hits (t : Tile) (x : ℤ) : ℤ :=
  if t.step ∣ x - t.residue then 1 else 0

def Tile.active (t : Tile) (band : ℤ) : Prop :=
  t.startBand ≤ band ∧ band < t.startBand + t.step

instance (t : Tile) (band : ℤ) : Decidable (t.active band) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Tile.cover (t : Tile) (width band x : ℤ) : ℤ :=
  if t.active band then t.hits (x + (band - t.startBand) * width) else 0

def Tile.enter (t : Tile) (band x : ℤ) : ℤ :=
  if band = t.startBand then t.hits x else 0

def Tile.leave (t : Tile) (band x : ℤ) : ℤ :=
  if band = t.startBand + t.step then t.hits x else 0

theorem Tile.hits_add (t : Tile) (x k : ℤ) : t.hits (x + t.step * k) = t.hits x := by
  unfold Tile.hits
  rw [show x + t.step * k - t.residue = x - t.residue + t.step * k by ring]
  simp

theorem Tile.advance (t : Tile) (hd : 0 < t.step) (w b x : ℤ) :
    t.cover w (b+1) x =
      t.cover w b (x+w) + t.enter (b+1) x - t.leave (b+1) x := by
  unfold Tile.cover Tile.active Tile.enter Tile.leave
  have align : x + w + (b - t.startBand) * w = x + (b + 1 - t.startBand) * w := by ring
  rw [align]
  by_cases h₁ : b+1 = t.startBand
  · have h₂ : ¬ b+1 = t.startBand+t.step := by omega
    simp [h₁, show ¬ t.startBand = t.startBand+t.step by omega, show ¬ t.startBand ≤ b by omega, hd]
  by_cases h₂ : b+1 = t.startBand+t.step
  · have hl : t.startBand ≤ b := by omega
    have hr : b < t.startBand+t.step := by omega
    simp [h₂,hl,hr,Tile.hits_add,ne_of_gt hd]
  have h : (t.startBand ≤ b+1 ∧ b+1 < t.startBand+t.step) ↔
    (t.startBand ≤ b ∧ b < t.startBand+t.step) := by omega
  by_cases hx : t.startBand ≤ b ∧ b < t.startBand+t.step
  · simp [h₁,h₂,h.mpr hx,hx]
  · simp [h₁,h₂,mt h.mp hx,hx]

theorem cover_all_widths {ι : Type} [Fintype ι] (T : ι → Tile)
    (hd : ∀ i, 0 < (T i).step) (hstart : ∀ i, 0 ≤ (T i).startBand)
    (n : ℕ)
    (balance : ∀ (b : ℕ), b < n → ∀ x : ℤ,
      (∑ i, (T i).enter b x) - (∑ i, (T i).leave b x) = if b = 0 then 1 else 0)
    (w : ℤ) (b : ℕ) (hb : b < n) (x : ℤ) :
    ∑ i, (T i).cover w b x = 1 := by
  induction b generalizing x with
  | zero =>
    have hz := balance 0 hb x
    have h (i : ι) : (T i).cover w 0 x = (T i).enter 0 x := by
      by_cases h0 : (T i).startBand = 0
      · simp [Tile.cover, Tile.active, Tile.enter, h0, hd]
      · have hp : 0 < (T i).startBand := lt_of_le_of_ne (hstart i) (Ne.symm h0)
        simp [Tile.cover, Tile.active, Tile.enter, hp.not_ge, hp.ne]
    have hh (i : ι) : (T i).leave 0 x = 0 := by
      have hp := hd i
      have hs := hstart i
      simp [Tile.leave, show (0 : ℤ) ≠ (T i).startBand + (T i).step by omega]
    simpa [h,hh] using hz
  | succ b ih =>
    have hprev := ih (by omega) (x+w)
    have hbal := balance (b+1) hb x
    simp only [Nat.cast_succ, Tile.advance _ (hd _), Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_ne_zero, if_false] at hbal
    linarith

theorem Tile.occurs_iff (t : Tile) {w b x : ℤ} (hw : 0 < w)
    (hx : 0 ≤ x) (hx' : x < w) (hr : 0 ≤ t.residue) (hr' : t.residue < t.step) :
    t.cover w b x = 1 ↔ ∃ j : ℤ, 0 ≤ j ∧ j < w ∧
      b*w+x = t.startBand*w + t.residue + j*t.step := by
  have hd : 0 < t.step := by omega
  unfold Tile.cover Tile.hits
  constructor
  · intro h
    split at h
    next ha =>
      obtain ⟨hb, he⟩ := ha
      split at h
      next hdiv =>
        obtain ⟨j,hj⟩ := hdiv
        have hlo := mul_nonneg (sub_nonneg.mpr hb) hw.le
        have hhi := mul_nonneg (show 0 ≤ t.startBand+t.step-1-b by omega) hw.le
        refine ⟨j, ?_, ?_, by nlinarith⟩
        · by_contra! hh
          have hz := mul_nonpos_of_nonneg_of_nonpos hd.le (show j+1 ≤ 0 by omega)
          nlinarith
        · by_contra! hh
          have hz := mul_nonneg (sub_nonneg.mpr hh) hd.le
          nlinarith
      next => norm_num at h
    next => norm_num at h
  · rintro ⟨j,hj,hj',hjEq⟩
    have ha : t.active b := by
      constructor
      · by_contra! hb
        have h1 := mul_nonneg (show 0 ≤ t.startBand-1-b by omega) hw.le
        have h2 := mul_nonneg hj hd.le
        nlinarith
      · by_contra! hb
        have h1 := mul_nonneg (show 0 ≤ b-t.startBand-t.step by omega) hw.le
        have h2 := mul_nonneg (show 0 ≤ w-1-j by omega) hd.le
        nlinarith
    have hdiv : t.step ∣ x + (b-t.startBand)*w-t.residue := ⟨j, by nlinarith⟩
    simp [ha,hdiv]

end BandTransfer

namespace BandTransfer

open OMA.S_oeis_a332784

theorem good_of_balanced {n w : ℕ} (hw : 0 < w) (T : Fin n → Tile)
    (hd : ∀ i, 0 < (T i).step) (hr : ∀ i, 0 ≤ (T i).residue)
    (hr' : ∀ i, (T i).residue < (T i).step) (hq : ∀ i, 0 ≤ (T i).startBand)
    (hend : ∀ i, (T i).startBand + (T i).step ≤ n)
    (hmono : Antitone fun i => (T i).step)
    (balance : ∀ (b : ℕ), b < n → ∀ x : ℤ,
      (∑ i, (T i).enter b x) - (∑ i, (T i).leave b x) = if b = 0 then 1 else 0) :
    ∃ f : Fin (w*n) → Fin n, Good w n f ∧
      ∀ (i : Fin (w*n)) (v : Fin n), f i = v ↔
        ∃ j : ℕ, j < w ∧ (i.val : ℤ) = (T v).startBand*w + (T v).residue + j*(T v).step := by
  classical
  have hwi : (0:ℤ) < w := by exact_mod_cast hw
  let P (i : Fin (w*n)) (v : Fin n) : Prop :=
    ∃ j : ℕ, j < w ∧ (i.val : ℤ) = (T v).startBand*w + (T v).residue + j*(T v).step
  have hu (i : Fin (w*n)) : ∃! v, P i v := by
    let b := i.val / w
    let x := i.val % w
    have hb : b < n := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using i.isLt)
    have hx : x < w := Nat.mod_lt _ hw
    have heq : (b : ℤ)*w+x = i.val := by
      exact_mod_cast Nat.div_add_mod' i.val w
    have hs := cover_all_widths T hd hq n balance (w:ℤ) b hb (x:ℤ)
    have hi (v : Fin n) : (T v).cover w b x = 1 ↔ P i v := by
      rw [Tile.occurs_iff _ hwi (by positivity) (by exact_mod_cast hx) (hr v) (hr' v), heq]
      constructor
      · rintro ⟨j,hj,hwj,he⟩
        refine ⟨j.toNat, by omega, ?_⟩
        simpa [Int.toNat_of_nonneg hj] using he
      · rintro ⟨j,hj,he⟩
        exact ⟨j, by positivity, by exact_mod_cast hj, he⟩
    have hval (v : Fin n) :
        (T v).cover w b x = if P i v then (1:ℤ) else 0 := by
      by_cases h : P i v
      · simp [h,(hi v).mpr h]
      · have hne := mt (hi v).mp h
        simp only [if_neg h]
        unfold Tile.cover Tile.hits at hne ⊢
        split <;> split_ifs at * <;> simp_all
    simp_rw [hval] at hs
    have hc : (Finset.univ.filter (P i)).card = 1 := by
      have hz : ((Finset.univ.filter (P i)).card : ℤ) = 1 := by
        rw [Finset.natCast_card_filter]
        exact hs
      exact_mod_cast hz
    simpa using (Finset.card_eq_one_iff_existsUnique.mp hc)
  choose f hf using fun i => (hu i).exists
  have specs (i : Fin (w*n)) (v : Fin n) : f i = v ↔ P i v :=
    ⟨fun h => h ▸ hf i, fun hv => (hu i).unique (hf i) hv⟩
  refine ⟨f, ?_, specs⟩
  let gap (v : Fin n) := (T v).step.toNat - 1
  have hgap (v : Fin n) : ((gap v + 1 : ℕ) : ℤ) = (T v).step := by
    have := hd v
    dsimp [gap]
    omega
  refine ⟨gap, fun v v' h => Nat.sub_le_sub_right (Int.toNat_le_toNat (hmono h)) 1, ?_⟩
  intro v
  let start := (T v).startBand.toNat*w+(T v).residue.toNat
  have hstart : (start : ℤ) = (T v).startBand*w + (T v).residue := by
    simp [start,Int.toNat_of_nonneg (hq v),Int.toNat_of_nonneg (hr v)]
  refine ⟨start, ?_, ?_⟩
  · intro j hj
    have h1 := mul_nonneg (show 0 ≤ (w:ℤ)-1-j by omega) (hd v).le
    have h2 := mul_nonneg (show 0 ≤ (n:ℤ)-(T v).startBand-(T v).step by linarith [hend v]) hwi.le
    have h3 := hr' v
    have hcast : (start:ℤ)+(j:ℤ)*((gap v + 1:ℕ):ℤ) < (w:ℤ)*n := by
      rw [hstart,hgap]
      nlinarith
    exact_mod_cast hcast
  · intro i
    rw [specs]
    constructor <;> rintro ⟨j,hj,he⟩ <;> refine ⟨j,hj,?_⟩
    · have h : (i.val:ℤ) = start + (j:ℤ)*((gap v+1:ℕ):ℤ) := by simpa [hstart,hgap] using he
      exact_mod_cast h
    · have h : (i.val:ℤ) = start + (j:ℤ)*((gap v+1:ℕ):ℤ) := by exact_mod_cast he
      simpa [hstart,hgap] using h

end BandTransfer

namespace A332784Transfer

open A332784Exceptional BandTransfer
open OMA.S_oeis_a332784

def encode {c n : ℕ} (t : OrdinaryTiling c n) (i : Fin n) : Tile :=
  ⟨(t.start i / c : ℕ), (t.start i % c : ℕ), (t.gap i + 1 : ℕ)⟩

def Canonical {c n : ℕ} (t : OrdinaryTiling c n) : Prop :=
  ∀ i, t.start i % c < t.gap i + 1

def Balanced {c n : ℕ} (t : OrdinaryTiling c n) : Prop :=
  ∀ (b : ℕ), b < n → ∀ x : ℤ,
    (∑ i, (encode t i).enter b x) - (∑ i, (encode t i).leave b x) = if b = 0 then 1 else 0

def shifted {c n : ℕ} (t : OrdinaryTiling c n) (w : ℕ) (i : Fin n) : ℕ :=
  t.start i / c*w + t.start i%c

theorem end_le {c n : ℕ} (t : OrdinaryTiling c n) (hc : 0<c) (hnc : n≤c) (i : Fin n) :
    t.start i/c + (t.gap i + 1) ≤ n := by
  have h := t.bounds i (c-1) (by omega)
  have h₁ := Nat.div_mul_le_self (t.start i) c
  have h₂ := t.small i
  have hi : c-1+1=c := by omega
  have h₃ : (c-1)*(t.gap i+1)+(t.gap i+1) = c*(t.gap i+1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one,hi]
  by_contra! q
  have h₄ := Nat.mul_le_mul_left c q
  nlinarith

noncomputable def transfer {c n : ℕ} (t : OrdinaryTiling c n) (hc : 0<c) (hnc : n≤c)
    (can : Canonical t) (bal : Balanced t) (w : ℕ) (hw : 0<w) : OrdinaryTiling w n := by
  have hd (i) : 0 < (encode t i).step := by simp [encode]
  have hr (i) : 0 ≤ (encode t i).residue := by exact Int.natCast_nonneg _
  have hr' (i) : (encode t i).residue < (encode t i).step := by dsimp only [encode]; exact_mod_cast can i
  have hq (i) : 0 ≤ (encode t i).startBand := by exact Int.natCast_nonneg _
  have he (i) : (encode t i).startBand+(encode t i).step ≤ n := by dsimp only [encode]; exact_mod_cast end_le t hc hnc i
  have mono : Antitone fun i => (encode t i).step := by
    intro i j hij
    have h := t.sorted hij
    simp only [encode,Nat.cast_add,Nat.cast_one]
    omega
  let bounds : ∀ i, ∀ j < w, shifted t w i + j*(t.gap i+1) < w*n := by
    intro i j hj
    have hh := end_le t hc hnc i
    have h1 := Nat.mul_le_mul_left w hh
    have h2 := Nat.mul_le_mul_right (t.gap i+1) (show j+1 ≤ w by omega)
    dsimp [shifted]
    have h3 := can i
    nlinarith
  have wit := good_of_balanced hw (encode t) hd hr hr' hq he mono bal
  let f := Classical.choose wit
  have hf := (Classical.choose_spec wit).2
  refine ⟨t.gap, shifted t w, t.sorted, t.small, bounds, position_bijective (w:=f) bounds ?_⟩
  intro v i
  rw [show f i = v ↔ _ from hf i v]
  constructor <;> rintro ⟨j,hj,eqn⟩ <;> refine ⟨j,hj,?_⟩
  · dsimp [encode] at eqn
    dsimp [shifted]
    exact_mod_cast eqn
  · dsimp [encode]
    dsimp [shifted] at eqn
    exact_mod_cast eqn

theorem roundtrip {c n w : ℕ} (t : OrdinaryTiling c n) (hc : 0<c) (hnc : n≤c)
    (can : Canonical t) (bal : Balanced t) (hw : 0<w) (hnw : n≤w)
    (can' : Canonical (transfer t hc hnc can bal w hw))
    (bal' : Balanced (transfer t hc hnc can bal w hw)) :
    transfer (transfer t hc hnc can bal w hw) hw hnw can' bal' c hc = t := by
  apply OrdinaryTiling.ext
  · rfl
  · funext i
    change ((t.start i / c*w+t.start i%c)/w*c+
      (t.start i/c*w+t.start i%c)%w) = t.start i
    have hmod : t.start i%c<w := lt_of_lt_of_le (can i) (by have := t.small i; omega)
    rw [Nat.mul_comm (t.start i/c) w, Nat.mul_add_div hw, Nat.div_eq_of_lt hmod, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hmod, Nat.div_add_mod']

theorem full_of_band_laws
    (laws : ∀ n : ℕ, 2 ≤ n → ∀ c : ℕ, (c=n ∨ c=n+1) →
      ∀ t : OrdinaryTiling c n, Canonical t ∧ Balanced t) :
    ∀ n : ℕ, 2 ≤ n → a n = a332783 n + Nat.factorial (n-1) := by
  apply full_of_tiling_equiv
  intro n hn
  have A := laws n hn n (Or.inl rfl)
  have B := laws n hn (n+1) (Or.inr rfl)
  exact ⟨{
    toFun := fun t => transfer t (by omega) le_rfl (A t).1 (A t).2 _ (by omega)
    invFun := fun t => transfer t (by omega) (by omega) (B t).1 (B t).2 _ (by omega)
    left_inv := fun t => roundtrip t _ _ _ _ _ _ _ _
    right_inv := fun t => roundtrip t _ _ _ _ _ _ _ _ }⟩

end A332784Transfer

namespace A332784Fourier
open Finset Complex
open scoped ComplexConjugate Polynomial

/-- The lower Fourier moments vanish on a nonempty finite support. -/
def Quiet {ι : Type*} (S : Finset ι) (z : ι → ℂ) (M : ℕ) : Prop :=
  ∀ k, 0<k → k<M → ∑ i ∈ S, z i^k = 0

def pol (m : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑ j ∈ range (m+1), a j*z^j

theorem pol_sum {ι : Type*} (S : Finset ι) (z : ι → ℂ) {m : ℕ} (a : ℕ → ℂ)
    (h : Quiet S z (m+2)) (ha : a 0 = 1) :
    (∑ i ∈ S, pol m a (z i)) = (S.card : ℂ) := by
  unfold pol
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single 0]
  · simp [ha]
  · intro j hj hne
    simp [h j (by omega) (by have := mem_range.mp hj; omega)]
  · simp

private theorem high_conj {z : ℂ} (hz : z*conj z=1) {p j : ℕ} (hj : j ≤ p) :
    z^p * conj (z^j) = z^(p-j) := by
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hj, pow_add]
  rw [mul_assoc, map_pow, ← mul_pow, hz, one_pow, mul_one]

private theorem endpoint (m : ℕ) (a : ℕ → ℂ) (z : ℂ) (hz : z*conj z=1) :
    (1+z^(m+2))*conj (z*pol m a z) =
      ∑ j ∈ range (m+1), conj (a j)*(conj (z^(j+1))+z^(m+2-(j+1))) := by
  have hP : z*pol m a z = ∑ j ∈ range (m+1), a j * z^(j+1) := by
    unfold pol
    rw [mul_sum]
    apply sum_congr rfl; intro j _
    rw [pow_succ]; ring
  rw [hP,map_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have he := high_conj hz (show j+1 ≤ m+2 by have := mem_range.mp hj; omega)
  rw [map_mul]
  linear_combination conj (a j)*he

theorem endpoint_sum {ι : Type*} (S : Finset ι) (z : ι → ℂ) {m : ℕ} (a : ℕ → ℂ)
    (h : Quiet S z (m+2)) (hu : ∀ i ∈ S, z i * conj (z i) = 1) :
    (∑ i ∈ S, (1+z i^(m+2))*conj (z i*pol m a (z i))) = 0 := by
  rw [sum_congr rfl (fun i hi => endpoint m a (z i) (hu i hi)),sum_comm]
  apply sum_eq_zero
  intro j hj; have hh := mem_range.mp hj
  rw [← mul_sum,sum_add_distrib,← map_sum,h (j+1) (by omega) (by omega),
    h (m+2-(j+1)) (by omega) (by omega)]
  simp

/-- A polynomial certificate forces at least one point into the prescribed arc. -/
theorem arc_of_certificate {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (z : ι → ℂ)
    {m : ℕ} (a : ℕ → ℂ) (ha : a 0=1) (γ : ℝ)
    (hc : ∀ w : ℂ, (w^2-2*(γ:ℂ)*w+1)*pol m a w=1+w^(m+2))
    (hu : ∀ i∈S, z i*conj (z i)=1) (h : Quiet S z (m+2)) :
    ∃ i ∈ S, γ ≤ (z i).re := by
  by_contra! hbad
  have nonzero : ∃ i ∈ S, pol m a (z i) ≠ 0 := by
    by_contra! hall
    have hh := pol_sum S z a h ha
    rw [sum_eq_zero hall] at hh
    exact (Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne' : (S.card : ℂ) ≠ 0) hh.symm
  have hevery (i) (hi : i∈S) :
      (1+z i^(m+2))*conj (z i*pol m a (z i)) =
        (2*((z i).re-γ)*normSq (pol m a (z i)) : ℝ) := by
    rw [← hc, map_mul]
    push_cast
    have hre : 2*((z i).re : ℂ) = z i+conj (z i) := by
      simpa using (Complex.add_conj (z i)).symm
    have hquad : z i^2-2*(γ:ℂ)*z i+1 = 2*((z i).re-γ : ℂ)*z i := by
      linear_combination -z i*hre - (hu i hi)
    rw [hquad, ← Complex.mul_conj]
    linear_combination 2*((z i).re-γ : ℂ)*pol m a (z i)*conj (pol m a (z i))*(hu i hi)
  have he := endpoint_sum S z a h hu
  rw [sum_congr rfl hevery,← Complex.ofReal_sum] at he
  have hreal := Complex.ofReal_eq_zero.mp he
  have hh : 0 < ∑ i ∈ S, -(2*((z i).re-γ)*normSq (pol m a (z i))) := by
    apply sum_pos'
    · intro i hi
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by have := hbad i hi; linarith) (normSq_nonneg _))
    · obtain ⟨i,hi,hn⟩ := nonzero
      refine ⟨i,hi,neg_pos.mpr (mul_neg_of_neg_of_pos ?_ (normSq_pos.mpr hn))⟩
      have := hbad i hi; linarith
  rw [sum_neg_distrib,hreal,neg_zero] at hh
  exact lt_irrefl _ hh


open Polynomial in
theorem polynomial_certificate (m : ℕ) :
    ∃ a : ℕ → ℂ, a 0 = 1 ∧ ∀ z : ℂ,
      (z^2-2*(Real.cos (Real.pi/(m+2)):ℂ)*z+1)*pol m a z = 1+z^(m+2) := by
  let θ : ℝ := Real.pi/(m+2)
  let α := Complex.exp ((θ:ℂ)*Complex.I)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < Real.pi := by
    dsimp [θ]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < m + 2)).mpr
    nlinarith [Real.pi_pos,Nat.cast_nonneg (α:=ℝ) m,mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α:=ℝ) m)]
  have hne : α ≠ conj α := by
    intro he
    have hh := congrArg Complex.im he
    change α.im = -α.im at hh
    have him : α.im = Real.sin θ := Complex.exp_ofReal_mul_I_im _
    linarith [Real.sin_pos_of_pos_of_lt_pi hθ hθ']
  have hau : α*conj α = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,Complex.norm_exp_ofReal_mul_I]; norm_num
  have hap : α^(m+2) = -1 := by
    unfold α
    rw [← Complex.exp_nat_mul]
    convert! Complex.exp_pi_mul_I using 2
    dsimp [θ]; push_cast
    have hn : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : m+2≠0)
    field_simp [hn]
  let f : ℂ[X] := X^(m+2)+C 1
  have hfac : X-C α ∣ f := dvd_iff_isRoot.mpr (by simp [IsRoot,f,hap])
  obtain ⟨g,hg⟩ := hfac
  have heval (w : ℂ) := congrArg (Polynomial.eval w) hg
  have hcv := heval (conj α)
  have hcp : (conj α)^(m+2) = -1 := by simpa using congrArg conj hap
  simp [f,hcp] at hcv
  have hroot : g.IsRoot (conj α) := by
    exact hcv.resolve_left (sub_ne_zero.mpr hne.symm)
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hroot
  have seq (z : ℂ) : z^(m+2) + 1 = (z-α)*(z-conj α)*p.eval z := by
    simpa [f,hp,mul_assoc] using heval z
  have hp0 : p.coeff 0 = 1 := by
    have hh := seq 0
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [hau] using hh.symm
  have hpn : p ≠ 0 := by intro hh; simp [hh] at hp0
  have degree := congrArg natDegree (hg.trans (congrArg ((X-C α)*·) hp))
  change f.natDegree = ((X-C α)*((X-C (conj α))*p)).natDegree at degree
  rw [natDegree_mul (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _) hpn),
    natDegree_mul (X_sub_C_ne_zero _) hpn,natDegree_X_sub_C,natDegree_X_sub_C] at degree
  have hfdeg : f.natDegree=m+2 := natDegree_X_pow_add_C
  refine ⟨p.coeff,hp0,?_⟩
  intro z
  have hev : pol m p.coeff z = p.eval z :=
    (p.eval_eq_sum_range' (by omega : p.natDegree < m+1) z).symm
  have hre : α+conj α = 2*(Real.cos θ:ℂ) := by
    rw [Complex.add_conj]; push_cast
    rw [show α.re=Real.cos θ from Complex.exp_ofReal_mul_I_re _]
    norm_cast
    push_cast
    rfl
  have he : (z-α)*(z-conj α) = z^2-2*(Real.cos θ:ℂ)*z+1 := by
    linear_combination -z*hre+hau
  rw [hev,← he,← seq,add_comm]

theorem support_meets_arc {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (z : ι → ℂ) (m : ℕ) (hu : ∀ i∈S, z i*conj (z i)=1)
    (hm : Quiet S z (m+2)) : ∃ i ∈ S, Real.cos (Real.pi/(m+2)) ≤ (z i).re := by
  obtain ⟨a,ha,hc⟩ := polynomial_certificate m
  exact arc_of_certificate S hS z a ha _ hc hu hm


/-- Residues in a complete common period. -/
def cls (L d r : ℕ) := (range L).filter (fun x => x%d=r)

theorem cls_eq {L d r : ℕ} (hd : 0<d) (hdL : d∣L) (hr : r<d) :
    cls L d r = (range (L/d)).image (fun j => r+j*d) := by
  obtain ⟨q,rfl⟩ := hdL
  ext x
  simp only [cls,mem_filter,mem_range,mem_image,Nat.mul_div_cancel_left _ hd]
  constructor
  · rintro ⟨hx,hm⟩
    exact ⟨x/d,(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using hx),
      by rw [← hm,Nat.mul_comm (x/d)]; exact Nat.mod_add_div _ _⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨?_,by simp [Nat.mod_eq_of_lt hr]⟩
    have h := Nat.mul_le_mul_right d (show j+1≤q from hj)
    nlinarith

theorem class_moment {L d r k : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    (hd : 0 < d) (hdL : d ∣ L) (hr : r < d) (hk : 0 < k) (hdk : d*k < L) :
    ∑ x ∈ cls L d r, (ζ^x)^k = 0 := by
  rw [cls_eq hd hdL hr,sum_image]
  · have he : (ζ^(d*k))^(L/d)=1 := by
      rw [← pow_mul,show d*k*(L/d)=L*k by
        have := Nat.div_mul_cancel hdL; nlinarith only [congrArg (·*k) this],
        pow_mul,hζ.pow_eq_one,one_pow]
    have hn : ζ^(d*k) ≠ 1 := fun h =>
      (not_le_of_gt hdk) (Nat.le_of_dvd (Nat.mul_pos hd hk) ((hζ.pow_eq_one_iff_dvd _).mp h))
    have hG := geom_sum_mul (ζ^(d*k)) (L/d)
    rw [he,sub_self] at hG
    have hz := (mul_eq_zero.mp hG).resolve_right (sub_ne_zero.mpr hn)
    have trans (j : ℕ) : (ζ^(r+j*d))^k = (ζ^r)^k*(ζ^(d*k))^j := by
      rw [pow_add,mul_pow,← pow_mul,← pow_mul,show (j*d)*k=d*k*j by ring,pow_mul ζ (d*k) j]
    simp_rw [trans,← mul_sum,hz,mul_zero]
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)

/-- Fourier moments of the uncovered set when full classes are disjoint. -/
theorem uncovered_quiet {ι : Type*} (A : Finset ι) (d r : ι → ℕ) {L D M : ℕ}
    (hL : L = D*M) (hD : 0 < D)
    (hp : ∀ i∈A, 0<d i ∧ d i≤D ∧ d i∣L ∧ r i<d i)
    (hdis : (A : Set ι).PairwiseDisjoint (fun i => cls L (d i) (r i)))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L) (ρ : ℂ) :
    Quiet (range L \ A.biUnion fun i => cls L (d i) (r i)) (fun x => ρ*ζ^x) M := by
  intro k hk hkm
  simp_rw [mul_pow,← mul_sum]
  suffices h : (∑ x ∈ range L \ A.biUnion (fun i => cls L (d i) (r i)), (ζ^x)^k) = 0 by rw [h,mul_zero]
  have hsub : (A.biUnion (fun i => cls L (d i) (r i))) ⊆ range L := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  have all := class_moment hζ (d:=1) (r:=0) (by omega) (one_dvd L) (by omega) hk
    (by simpa [hL] using hkm.trans_le (by simpa using Nat.mul_le_mul_right M hD : M ≤ D*M))
  have all' : (∑ x ∈ range L, (ζ^x)^k)=0 := by simpa [cls,Nat.mod_one] using all
  have other : (∑ x ∈ A.biUnion (fun i => cls L (d i) (r i)), (ζ^x)^k)=0 := by
    rw [sum_biUnion hdis]
    apply sum_eq_zero
    intro i hi
    obtain ⟨hd,hb,hdiv,hr⟩ := hp i hi
    apply class_moment hζ hd hdiv hr hk
    rw [hL]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right k hb) (Nat.mul_lt_mul_of_pos_left hkm hD)
  have hh := sum_sdiff hsub (f:=fun x => (ζ^x)^k)
  simpa [other,all'] using hh


noncomputable def angle (L D x : ℕ) : ℝ := Real.pi*(2*(x:ℝ) - D + 1)/L

theorem outside_arc {L D M x : ℕ} (hL : L=D*M) (hd : 0<D) (hm : 0<M)
    (hx : D≤x) (hxl : x < L) : Real.cos (angle L D x) < Real.cos (Real.pi/M) := by
  have hlpos : (0:ℝ) < L := by exact_mod_cast (hL ▸ Nat.mul_pos hd hm)
  have hdpos : (0:ℝ) < D := by exact_mod_cast hd
  have hmpos : (0:ℝ) < M := by exact_mod_cast hm
  have h1 : (D:ℝ) ≤ x := by exact_mod_cast hx
  have h2 : (x:ℝ)+1 ≤ L := by exact_mod_cast hxl
  have eq : Real.pi / M = Real.pi * D / L := by
    rw [hL]; push_cast; field_simp
  have low : Real.pi/M < angle L D x := by
    rw [eq,angle,div_lt_div_iff_of_pos_right hlpos]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  have high : angle L D x < 2*Real.pi - Real.pi/M := by
    rw [eq,angle,lt_sub_iff_add_lt,← add_div,div_lt_iff₀ hlpos]
    have hh := mul_lt_mul_of_pos_left (show 2*(x:ℝ)+1 < 2*L by linarith) Real.pi_pos
    linarith
  have αpos : 0 ≤ Real.pi / (M:ℝ) := by positivity
  by_cases he : angle L D x ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi αpos he low
  · rw [← Real.cos_two_pi_sub (angle L D x)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi αpos (by linarith) (by linarith)

theorem quiet_angle {ι : Type*} (A : Finset ι) (d r : ι → ℕ) {L D M : ℕ}
    (hL : L=D*M) (hD : 0<D) (hM : 0<M)
    (hp : ∀ i∈A, 0<d i ∧ d i≤D ∧ d i∣L ∧ r i<d i)
    (hdis : (A : Set ι).PairwiseDisjoint (fun i => cls L (d i) (r i))) :
    Quiet (range L \ A.biUnion fun i => cls L (d i) (r i))
      (fun x => Complex.exp ((angle L D x : ℂ)*Complex.I)) M := by
  let ζ := Complex.exp (2*Real.pi*Complex.I/L)
  let ρ := Complex.exp ((Real.pi:ℂ)*(1-D)/L*Complex.I)
  have he : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp _ (hL ▸ (Nat.mul_pos hD hM).ne')
  have hfun (x : ℕ) : Complex.exp ((angle L D x : ℂ)*Complex.I) = ρ*ζ^x := by
    unfold ρ ζ angle
    rw [← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1; push_cast; ring
  simpa only [hfun] using uncovered_quiet A d r hL hD hp hdis (ζ:=ζ) he ρ

/-- Disjoint residue classes of moduli at most D covering D consecutive integers cover all naturals. -/
theorem complete_of_cover_band {ι : Type*} (A : Finset ι) (d r : ι → ℕ) (D : ℕ) (hd : 0<D)
    (hp : ∀ i∈A, 0<d i ∧ d i≤D ∧ r i<d i)
    (hdis : ∀ i∈A, ∀ j∈A, i ≠ j → ∀ x : ℕ, x%(d i)=r i → x%(d j)≠r j)
    (hcover : ∀ x<D, ∃ i∈A, x%(d i)=r i) :
    ∀ x : ℕ, ∃ i∈A, x%(d i)=r i := by
  classical
  intro x
  by_contra! miss
  let M := ∏ i ∈ A, d i
  let L := D*M
  let S := range L \ A.biUnion fun i => cls L (d i) (r i)
  have hm : 0<M := prod_pos (fun i hi => (hp i hi).1)
  have hl : 0<L := Nat.mul_pos hd hm
  have hdiv (i) (hi : i∈A) : d i ∣ L :=
    (Finset.dvd_prod_of_mem (fun i => d i) hi).trans (dvd_mul_left _ _)
  have hS : S.Nonempty := by
    refine ⟨x%L,mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hl),?_⟩⟩
    intro hhit
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hhit
    exact miss i hi ((Nat.mod_mod_of_dvd x (hdiv i hi)).symm.trans (mem_filter.mp hr).2)
  have beyond (x : ℕ) (hx : x ∈ S) : D≤x ∧ x < L := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    refine ⟨?_,mem_range.mp hx⟩
    by_contra! hh
    obtain ⟨i,hi,he⟩ := hcover x hh
    exact hn (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,he⟩⟩)
  have hm2 : 2 ≤ M := by
    obtain ⟨y,hy⟩ := hS
    obtain ⟨hb,hy⟩ := beyond y hy
    by_contra! ht
    have he : M=1 := by omega
    simp [L,he] at hy
    omega
  obtain ⟨m,hem⟩ : ∃ m, M=m+2 := ⟨M-2,by omega⟩
  let z (x : ℕ) := Complex.exp ((angle L D x : ℂ)*Complex.I)
  have hu (x) (_ : x∈S) : z x*conj (z x)=1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,Complex.norm_exp_ofReal_mul_I]; norm_num
  have hp' (i) (hi : i∈A) := And.intro (hp i hi).1
    (And.intro (hp i hi).2.1 (And.intro (hdiv i hi) (hp i hi).2.2))
  have hdis' : (A : Set ι).PairwiseDisjoint (fun i => cls L (d i) (r i)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact hdis i hi j hj hij w (mem_filter.mp hw).2 (mem_filter.mp hw').2
  have hq : Quiet S z M := quiet_angle A d r rfl hd hm hp' hdis'
  obtain ⟨y,hy,hcos⟩ := support_meets_arc S hS z m hu (hem ▸ hq)
  obtain ⟨hlow,hhigh⟩ := beyond y hy
  have hlt := outside_arc (show L=D*M from rfl) hd hm hlow hhigh
  change Real.cos (Real.pi/(m+2)) ≤ (Complex.exp ((angle L D y : ℂ)*Complex.I)).re at hcos
  rw [Complex.exp_ofReal_mul_I_re] at hcos
  rw [hem,Nat.cast_add,Nat.cast_ofNat] at hlt
  exact hlt.not_ge hcos

end A332784Fourier

namespace A332784Height

def InClass (s d x : ℤ) : Prop := d ∣ x-s

instance (s d x : ℤ) : Decidable (InClass s d x) := inferInstanceAs (Decidable (d ∣ x-s))

def addClass (H : ℤ → ℤ) (s d x : ℤ) : ℤ :=
  if InClass s d x then H x+d else H x

def Separates (H : ℤ → ℤ) : Prop := ∀ k : ℤ, Function.Injective (fun x => x-k*H x)

theorem separates_zero : Separates (fun _ => 0) := by
  intro k x y eqn
  simpa using eqn

theorem class_shift (s d x k : ℤ) : InClass s d (x-k*d) ↔ InClass s d x := by
  unfold InClass
  rw [show x-k*d-s = (x-s)-d*k by ring]
  exact dvd_sub_left (dvd_mul_right d k)

theorem separates_addClass (H : ℤ → ℤ) (s d q : ℤ) (inj : Separates H)
    (flat : ∀ x, InClass s d x → H x=q) : Separates (addClass H s d) := by
  intro k x y eqn
  change x-k*addClass H s d x = y-k*addClass H s d y at eqn
  have move (v : ℤ) (hv : InClass s d v) :
      v-k*addClass H s d v = (v-k*d)-k*H (v-k*d) := by
    have hb := (class_shift s d v k).mpr hv
    simp only [addClass, if_pos hv, flat _ hv, flat _ hb]
    ring
  by_cases hx : InClass s d x <;> by_cases hy : InClass s d y
  · rw [move _ hx, move _ hy] at eqn
    have eq' : x-k*d=y-k*d := inj k eqn
    omega
  · rw [move _ hx, addClass, if_neg hy] at eqn
    have eq' : x-k*d=y := inj k eqn
    exact False.elim (hy (eq' ▸ (class_shift s d x k).mpr hx))
  · rw [move _ hy, addClass, if_neg hx] at eqn
    have eq' : x=y-k*d := inj k eqn
    exact False.elim (hx (eq' ▸ (class_shift s d y k).mpr hy))
  · simp only [addClass, if_neg hx, if_neg hy] at eqn
    exact inj k eqn

/-- A fitting tile can only see minimum-height cells at each of its sampled positions. -/
theorem sampled_flat (H : ℤ → ℤ) (m : ℕ) (s d q r : ℤ) (hm : 0 < (m:ℤ)) (hd : d ≤ m)
    (hr : r < m) (lower : ∀ x, q ≤ H x) (inj : Separates H)
    (fits : ∀ j : ℕ, j < m → (m:ℤ)*(H (s+j*d)-q) ≤ r+j*d) :
    ∀ j : ℕ, j < m → H (s+j*d)=q := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let h := H (s+j*d)-q
    have hh : 0 ≤ h := by dsimp [h]; have := lower (s+j*d); omega
    have hb : h ≤ (j:ℤ) := by
      have hfit := fits j hj
      have hprod := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg j)
      by_contra! hyp
      have hmul := mul_le_mul_of_nonneg_left (show (j:ℤ)+1 ≤ h by omega) hm.le
      dsimp [h] at hmul
      nlinarith
    by_contra! hne
    have hpos : 0 < h := by dsimp [h]; have := lower (s+j*d); omega
    let k := ((j:ℤ)-h).toNat
    have hk : (k:ℤ) = (j:ℤ)-h := Int.toNat_of_nonneg (by omega)
    have hkj : k < j := by omega
    have hk0 := ih k hkj (by omega)
    have eqn : (s+j*d)-d*H (s+j*d) = (s+k*d)-d*H (s+k*d) := by
      rw [hk0,hk]
      dsimp [h]
      ring
    have same : s+j*d=s+k*d := inj d eqn
    by_cases hd0 : d=0
    · subst d
      exact hne (by simpa using hk0)
    · have this : (j:ℤ)=(k:ℤ) := by
        exact mul_right_cancel₀ hd0 (add_left_cancel same)
      omega

/-- Two compatible integer residue classes already meet among the first e indices in one class. -/
theorem sampled_meet {s d a e x : ℤ} (he : 0 < e) (hC : InClass s d x)
    (hE : InClass a e x) : ∃ j : ℕ, (j:ℤ) < e ∧ InClass a e (s+j*d) := by
  obtain ⟨k,hk⟩ := hC
  obtain ⟨z,hz⟩ := hE
  have hj0 := Int.emod_nonneg k he.ne'
  refine ⟨(k%e).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hj0]
    exact Int.emod_lt_of_pos k he
  · unfold InClass
    refine ⟨z-d*(k/e), ?_⟩
    rw [Int.toNat_of_nonneg hj0]
    have hdiv := Int.emod_add_mul_ediv k e
    linear_combination hz - hk + d*hdiv


end A332784Height

namespace A332784Height
open Finset

theorem complete_int_band {ι : Type*} (A : Finset ι) (d : ι → ℕ) (s : ι → ℤ)
    (m : ℕ) (base : ℤ) (hm : 0 < m) (hd : ∀ i∈A, 0 < d i ∧ d i ≤ m)
    (sep : ∀ i∈A, ∀ j∈A, i ≠ j → ∀ z, InClass (s i) (d i) z → ¬ InClass (s j) (d j) z)
    (cover : ∀ k : ℕ, k < m → ∃ i∈A, InClass (s i) (d i) (base+k)) :
    ∀ z : ℤ, ∃ i∈A, InClass (s i) (d i) z := by
  classical
  let r (i : ι) := ((s i-base)%(d i:ℤ)).toNat
  have cast_r (i) (hi : i∈A) : (r i : ℤ) = (s i-base)%(d i:ℤ) := by
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hd i hi).1.ne'))
  have hp (i) (hi : i∈A) : 0 < d i ∧ d i ≤ m ∧ r i < d i := by
    refine ⟨(hd i hi).1,(hd i hi).2,?_⟩
    have h := Int.emod_lt_of_pos (s i-base) (show (0:ℤ) < d i by exact_mod_cast (hd i hi).1)
    rw [← cast_r i hi] at h
    exact_mod_cast h
  have iff_ (i) (hi : i∈A) (x : ℕ) : x%(d i)=r i ↔ InClass (s i) (d i) (base+x) := by
    have cast_ : x%(d i)=r i ↔ (x:ℤ)%(d i:ℤ)=(r i:ℤ) := by exact_mod_cast Iff.rfl
    rw [cast_,cast_r i hi]
    change (x:ℤ) ≡ (s i-base) [ZMOD (d i:ℤ)] ↔ _
    rw [Int.modEq_iff_dvd, InClass]
    rw [show s i-base-x = -(base+x-s i) by ring]
    exact dvd_neg
  have complete := A332784Fourier.complete_of_cover_band A d r m hm hp
    (fun i hi j hj hne x h1 h2 => sep i hi j hj hne (base+x) ((iff_ i hi x).mp h1) ((iff_ j hj x).mp h2))
    (fun x hx => by obtain ⟨i,hi,h⟩ := cover x hx; exact ⟨i,hi,(iff_ i hi x).mpr h⟩)
  let L := ∏ i∈A, d i
  have hL : 0 < L := prod_pos fun i hi => (hd i hi).1
  intro z
  let k := ((z-base)%(L:ℤ)).toNat
  have hk : (k:ℤ)=(z-base)%(L:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hL.ne'))
  obtain ⟨i,hi,he⟩ := complete k
  have ha := (iff_ i hi k).mp he
  have hdL : d i ∣ L := dvd_prod_of_mem d hi
  have hiL : (d i:ℤ) ∣ (L:ℤ) := by exact_mod_cast hdL
  have hdiff : (L:ℤ) ∣ z-base-k := by
    refine ⟨(z-base)/(L:ℤ), ?_⟩
    rw [hk]
    have := Int.emod_add_mul_ediv (z-base) (L:ℤ)
    omega
  refine ⟨i,hi,?_⟩
  unfold InClass at *
  rw [show z-s i = (z-base-k)+(base+k-s i) by ring]
  exact dvd_add (hiL.trans hdiff) ha

end A332784Height

namespace A332784Height
open A332784Exceptional A332784Transfer Finset

def stride {m n : ℕ} (t : OrdinaryTiling m n) (i : Fin n) := t.gap i + 1
def firstRow {m n : ℕ} (t : OrdinaryTiling m n) (i : Fin n) := t.start i/m
def offset {m n : ℕ} (t : OrdinaryTiling m n) (i : Fin n) := t.start i%m

def Active {m n : ℕ} (t : OrdinaryTiling m n) (i : Fin n) (b : ℕ) : Prop :=
  firstRow t i ≤ b ∧ b < firstRow t i+stride t i

def At {m n : ℕ} (t : OrdinaryTiling m n) (i : Fin n) (b : ℕ) (z : ℤ) : Prop :=
  Active t i b ∧ InClass (t.start i) (stride t i) z

instance {m n : ℕ} (t : OrdinaryTiling m n) (i : Fin n) (b : ℕ) (z : ℤ) : Decidable (At t i b z) := by
  unfold At Active
  infer_instance

def Cell {m n : ℕ} (t : OrdinaryTiling m n) (i : Fin n) (x : ℕ) : Prop :=
  ∃ j < m, x=t.start i+j*stride t i

theorem start_eq {m n : ℕ} (t : OrdinaryTiling m n) (i : Fin n) :
    t.start i=firstRow t i*m+offset t i := (Nat.div_add_mod' _ _).symm

theorem class_iff_cover {m n : ℕ} (t : OrdinaryTiling m n) (i : Fin n) (b : ℕ) (z : ℤ) :
    (encode t i).cover m b (z-b*m) = if At t i b z then 1 else 0 := by
  classical
  have hstart : (t.start i:ℤ) = (firstRow t i:ℤ)*m + offset t i := by exact_mod_cast start_eq t i
  have hdv : (stride t i:ℤ) ∣ z-(t.start i:ℤ) ↔
      (stride t i:ℤ) ∣ z-b*m+((b:ℤ)-firstRow t i)*m-offset t i := by
    rw [hstart]
    ring_nf
  have active : (encode t i).active b ↔ Active t i b := by
    unfold BandTransfer.Tile.active encode Active firstRow stride
    push_cast
    omega
  unfold BandTransfer.Tile.cover
  by_cases ha : Active t i b
  · rw [if_pos (active.mpr ha)]
    unfold BandTransfer.Tile.hits
    change (if (stride t i:ℤ) ∣ z-b*m+((b:ℤ)-firstRow t i)*m-offset t i then 1 else 0) = _
    simp only [← hdv, At, ha, true_and, InClass]
  · simp [mt active.mp ha, At, ha]

theorem cell_iff_at {m n : ℕ} (t : OrdinaryTiling m n) (hm : 0 < m) (i : Fin n)
    (can : offset t i < stride t i) (x : ℕ) : Cell t i x ↔ At t i (x/m) x := by
  classical
  let b := x/m
  let r := x%m
  have hr : (r:ℤ) < m := by exact_mod_cast Nat.mod_lt x hm
  have eqn : (x:ℤ) = (b:ℤ)*m+r := by exact_mod_cast (Nat.div_add_mod' x m).symm
  have off : (encode t i).residue < (encode t i).step := by
    dsimp only [encode]
    exact_mod_cast can
  have he := (encode t i).occurs_iff (w:=(m:ℤ)) (b:=(b:ℤ)) (x:=(r:ℤ))
    (by exact_mod_cast hm) (Int.natCast_nonneg r) hr (Int.natCast_nonneg _) off
  have hstart : (t.start i:ℤ) = (firstRow t i:ℤ)*m + offset t i := by exact_mod_cast start_eq t i
  rw [show (r:ℤ)=(x:ℤ)-(b:ℤ)*m by omega, class_iff_cover] at he
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at he
  have sum : (b:ℤ)*m+((x:ℤ)-(b:ℤ)*m)=x := by ring
  rw [sum] at he
  change At t i b x ↔ ∃ j : ℤ, 0 ≤ j ∧ j < m ∧
      (x:ℤ)=(firstRow t i:ℤ)*m+offset t i+j*(stride t i:ℤ) at he
  rw [← hstart] at he
  constructor
  · rintro ⟨j,hj,eq'⟩
    exact he.mpr ⟨j,Int.natCast_nonneg _,by exact_mod_cast hj,by exact_mod_cast eq'⟩
  · intro ha
    obtain ⟨j,hj,hjm,hx⟩ := he.mp ha
    use j.toNat
    constructor
    · omega
    · have hj' : (j.toNat:ℤ)=j := Int.toNat_of_nonneg hj
      exact_mod_cast (show (x:ℤ)=(t.start i:ℤ)+(j.toNat:ℤ)*(stride t i:ℤ) by simpa [hj'] using hx)

theorem cell_unique {m n : ℕ} (t : OrdinaryTiling m n) {u v : Fin n} {x : ℕ}
    (h : Cell t u x) (h' : Cell t v x) : u=v := by
  obtain ⟨j,hj,he⟩ := h
  obtain ⟨k,hk,hf⟩ := h'
  have same : position t.bounds (u,⟨j,hj⟩) = position t.bounds (v,⟨k,hk⟩) := Fin.ext (he.symm.trans hf)
  exact congrArg Prod.fst (t.covers.1 same)

theorem some_cell {m n : ℕ} (t : OrdinaryTiling m n) (x : ℕ) (hx : x < m*n) :
    ∃ i, Cell t i x := by
  obtain ⟨⟨v,j⟩,he⟩ := t.covers.2 ⟨x,hx⟩
  exact ⟨v,j.val,j.isLt,(congrArg Fin.val he).symm⟩

structure State {m n : ℕ} (t : OrdinaryTiling m n) (p : ℕ) (H : ℤ → ℤ) : Prop where
  can : ∀ i, t.start i < p → offset t i < stride t i
  inj : Separates H
  levels : ∀ b : ℕ, ∀ z : ℤ, (b:ℤ) < H z ↔ ∃ i, t.start i < p ∧ At t i b z
  unique : ∀ b z i j, t.start i < p → t.start j < p → At t i b z → At t j b z → i=j

theorem state_zero {m n : ℕ} (t : OrdinaryTiling m n) : State t 0 (fun _ => 0) := by
  exact ⟨by simp, separates_zero, by simp, by simp⟩

end A332784Height

namespace A332784Height
open A332784Exceptional Finset

theorem start_injective {m n : ℕ} (t : OrdinaryTiling m n) (hm : 0 < m) :
    Function.Injective t.start := by
  intro i j eqn
  apply cell_unique t (x:=t.start i)
  · exact ⟨0,hm,by simp⟩
  · exact ⟨0,hm,by simpa using eqn⟩

theorem frontier_flat {m n p : ℕ} (t : OrdinaryTiling m n) (hm : 0 < m) (hnm : n ≤ m)
    (H : ℤ → ℤ) (st : State t p H) (v : Fin n) (hv : t.start v=p)
    (lower : ∀ z, (firstRow t v:ℤ) ≤ H z) :
    ∀ z, InClass p (stride t v) z → H z=firstRow t v := by
  let d := stride t v
  let q := firstRow t v
  let r := offset t v
  have hd : d ≤ m := (t.small v).trans_le hnm
  have sr := start_eq t v
  have fits (j : ℕ) (hj : j < m) : (m:ℤ)*(H ((p:ℤ)+j*d)-q) ≤ r+j*d := by
    let x := p+j*d
    have cell : Cell t v x := ⟨j,hj,by dsimp [x,d]; rw [hv]⟩
    have bound : H x ≤ (x/m:ℕ) := by
      by_contra! h
      obtain ⟨u,hu,hat⟩ := (st.levels (x/m) x).mp h
      have ev := cell_unique t ((cell_iff_at t hm u (st.can u hu) x).mpr hat) cell
      subst u
      omega
    have u := mul_le_mul_of_nonneg_right bound (Int.natCast_nonneg m)
    have z := Nat.div_mul_le_self x m
    have z' : ((x/m:ℕ):ℤ)*m ≤ (x:ℤ) := by exact_mod_cast z
    have sx : (p:ℤ) = (q:ℤ)*m+r := by exact_mod_cast hv ▸ sr
    have xc : (x:ℤ) = (p:ℤ)+j*d := by simp [x]
    rw [← xc]
    nlinarith
  have sample := sampled_flat H m p d q r (by exact_mod_cast hm) (by exact_mod_cast hd)
    (by exact_mod_cast Nat.mod_lt (t.start v) hm) lower st.inj fits
  intro z hC
  by_contra! hne
  have high : (q:ℤ) < H z := lt_of_le_of_ne (lower z) (Ne.symm hne)
  obtain ⟨u,hu,act,hE⟩ := (st.levels q z).mp high
  obtain ⟨j,hj,meet⟩ := sampled_meet (show (0:ℤ) < stride t u by dsimp [stride]; omega) hC hE
  have jm : j < m := by
    have h : j < stride t u := by exact_mod_cast hj
    exact h.trans_le ((t.small u).trans_le hnm)
  have above := (st.levels q ((p:ℤ)+j*d)).mpr ⟨u,hu,act,meet⟩
  exact (ne_of_lt above) (sample j jm).symm

theorem canonical_frontier {m n p : ℕ} (t : OrdinaryTiling m n) (hm : 0 < m)
    (H : ℤ → ℤ) (st : State t p H) (v : Fin n) (hv : t.start v=p)
    (flat : ∀ z, InClass p (stride t v) z → H z=firstRow t v) :
    offset t v < stride t v := by
  by_contra! h
  let d := stride t v
  let q := firstRow t v
  let r := offset t v
  let x := q*m+(r-d)
  have hr : r < m := Nat.mod_lt _ hm
  have hd : 0 < d := Nat.zero_lt_succ _
  have sr : p=q*m+r := hv ▸ start_eq t v
  have he : x+d=p := by dsimp [x]; omega
  have xp : x < p := by omega
  have hpb := t.bounds v 0 hm
  simp only [zero_mul,add_zero,hv] at hpb
  obtain ⟨u,j,hj,eqn⟩ := some_cell t x (xp.trans hpb)
  have hu : t.start u < p := by omega
  have ha := (cell_iff_at t hm u (st.can u hu) x).mp ⟨j,hj,eqn⟩
  have xrow : x/m=q := by
    dsimp [x]
    rw [Nat.mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt (show r-d < m by omega),add_zero]
  have high := (st.levels (x/m) x).mpr ⟨u,hu,ha⟩
  rw [xrow] at high
  have ic : InClass p d x := by
    refine ⟨-1,?_⟩
    have e' : (x:ℤ)+d=p := by exact_mod_cast he
    linarith
  exact high.ne (flat x ic).symm

theorem state_insert {m n p : ℕ} (t : OrdinaryTiling m n) (hm : 0 < m)
    (H : ℤ → ℤ) (st : State t p H) (v : Fin n) (hv : t.start v=p)
    (can : offset t v < stride t v)
    (flat : ∀ z, InClass p (stride t v) z → H z=firstRow t v) :
    State t (p+1) (addClass H p (stride t v)) := by
  have mem (i : Fin n) : t.start i < p+1 ↔ t.start i < p ∨ i=v := by
    constructor
    · intro hi
      by_cases h : t.start i < p
      · exact Or.inl h
      · exact Or.inr (start_injective t hm (by omega))
    · rintro (h|rfl) <;> omega
  have cross (b : ℕ) (z : ℤ) (i : Fin n) (hi : t.start i < p) (a : At t i b z)
      (av : At t v b z) : False := by
    have h := (st.levels b z).mpr ⟨i,hi,a⟩
    have hq := av.1.1
    have ic := av.2
    rw [hv] at ic
    rw [flat z ic] at h
    omega
  constructor
  · intro i hi
    rcases (mem i).mp hi with h|rfl
    · exact st.can _ h
    · exact can
  · exact separates_addClass H p (stride t v) (firstRow t v) st.inj flat
  · intro b z
    have assoc : (∃ i, t.start i < p+1 ∧ At t i b z) ↔
        (∃ i, t.start i < p ∧ At t i b z) ∨ At t v b z := by
      simp_rw [mem]
      constructor
      · rintro ⟨i,h,ha⟩
        rcases h with hi|rfl
        · exact Or.inl ⟨i,hi,ha⟩
        · exact Or.inr ha
      · rintro (⟨i,hi,ha⟩|ha)
        · exact ⟨i,Or.inl hi,ha⟩
        · exact ⟨v,Or.inr rfl,ha⟩
    rw [assoc, ← st.levels b z]
    by_cases hc : InClass p (stride t v) z
    · simp only [addClass,flat z hc,At,Active,hv,hc,and_true]
      have := Nat.zero_lt_succ (t.gap v)
      dsimp [stride]
      omega
    · simp [addClass,hc,At,hv]
  · intro b z i j hi hj a a'
    rcases (mem i).mp hi with h|rfl <;> rcases (mem j).mp hj with h'|rfl
    · exact st.unique _ _ _ _ h h' a a'
    · exact False.elim (cross b z i h a a')
    · exact False.elim (cross b z j h' a' a)
    · rfl

end A332784Height

namespace A332784Height
open A332784Exceptional Finset

theorem skip {m n p : ℕ} (t : OrdinaryTiling m n) (H : ℤ → ℤ) (st : State t p H)
    (none : ¬ ∃ i, t.start i=p) : State t (p+1) H := by
  have iff_ (i : Fin n) : t.start i < p+1 ↔ t.start i < p := by
    have hn : t.start i ≠ p := fun he => none ⟨i,he⟩
    omega
  refine ⟨fun i hi => st.can i ((iff_ i).mp hi), st.inj, ?_, ?_⟩
  · intro b z
    simp only [iff_]
    exact st.levels b z
  · intro b z i j hi hj
    exact st.unique b z i j ((iff_ _).mp hi) ((iff_ _).mp hj)

theorem sweep_row {m n q : ℕ} (t : OrdinaryTiling m n) (hm : 0 < m) (hnm : n ≤ m)
    (H : ℤ → ℤ) (st : State t (q*m) H) (lower : ∀ z, (q:ℤ) ≤ H z) :
    ∀ r ≤ m, ∃ H' : ℤ → ℤ, State t (q*m+r) H' ∧ ∀ z, (q:ℤ) ≤ H' z := by
  intro r
  induction r with
  | zero => intro _; exact ⟨H,by simpa using st,lower⟩
  | succ r ih =>
    intro hr
    obtain ⟨F,hs,lo⟩ := ih (by omega)
    let p := q*m+r
    by_cases present : ∃ v, t.start v=p
    · obtain ⟨v,hv⟩ := present
      have row : firstRow t v=q := by
        unfold firstRow
        rw [hv]
        dsimp [p]
        rw [Nat.mul_comm q m,Nat.mul_add_div hm,Nat.div_eq_of_lt (show r < m by omega),add_zero]
      have lb : ∀ z, (firstRow t v:ℤ) ≤ F z := by simpa only [row] using lo
      have flat := frontier_flat t hm hnm F hs v hv lb
      have can := canonical_frontier t hm F hs v hv flat
      refine ⟨addClass F p (stride t v),state_insert t hm F hs v hv can flat,?_⟩
      intro z
      unfold addClass
      split <;> have := lo z <;> omega
    · exact ⟨F,skip t F hs present,lo⟩

theorem raise_lower {m n q : ℕ} (t : OrdinaryTiling m n) (hm : 0 < m) (hnm : n ≤ m)
    (hq : q < n) (H : ℤ → ℤ) (st : State t ((q+1)*m) H) :
    ∀ z, ((q+1:ℕ):ℤ) ≤ H z := by
  classical
  let A := univ.filter (fun i => t.start i < (q+1)*m ∧ Active t i q)
  have mem (i : Fin n) : i∈A ↔ t.start i < (q+1)*m ∧ Active t i q := by simp [A]
  have hp (i : Fin n) (_ : i∈A) : 0 < stride t i ∧ stride t i ≤ m :=
    ⟨Nat.zero_lt_succ _,(t.small i).trans_le hnm⟩
  have dis (i) (hi : i∈A) (j) (hj : j∈A) (ne : i ≠ j) (z : ℤ)
      (c1 : InClass (t.start i) (stride t i) z) (c2 : InClass (t.start j) (stride t j) z) : False := by
    obtain ⟨hi,ai⟩ := (mem i).mp hi
    obtain ⟨hj,aj⟩ := (mem j).mp hj
    exact ne (st.unique q z i j hi hj ⟨ai,c1⟩ ⟨aj,c2⟩)
  have inrow (r : ℕ) (hr : r < m) : ∃ i∈A, InClass (t.start i) (stride t i) ((q:ℤ)*m+r) := by
    let x := q*m+r
    have hx : x < (q+1)*m := by dsimp [x]; rw [Nat.succ_mul]; omega
    have leB : (q+1)*m ≤ m*n := by rw [Nat.mul_comm m n]; exact Nat.mul_le_mul_right m hq
    obtain ⟨i,cell⟩ := some_cell t x (hx.trans_le leB)
    have hi : t.start i < (q+1)*m := by obtain ⟨j,hj,eqn⟩ := cell; omega
    have ar := (cell_iff_at t hm i (st.can i hi) x).mp cell
    have row : x/m=q := by
      dsimp [x]
      rw [Nat.mul_comm q m,Nat.mul_add_div hm,Nat.div_eq_of_lt hr,add_zero]
    rw [row] at ar
    exact ⟨i,(mem i).mpr ⟨hi,ar.1⟩,by simpa [x] using ar.2⟩
  intro z
  obtain ⟨i,hi,hc⟩ := complete_int_band A (stride t) (fun i => t.start i) m ((q:ℤ)*m) hm hp dis inrow z
  obtain ⟨hi,act⟩ := (mem i).mp hi
  have high := (st.levels q z).mpr ⟨i,hi,act,hc⟩
  omega

theorem sweep {m n : ℕ} (t : OrdinaryTiling m n) (hm : 0 < m) (hnm : n ≤ m) :
    ∀ q ≤ n, ∃ H : ℤ → ℤ, State t (q*m) H ∧ ∀ z, (q:ℤ) ≤ H z := by
  intro q
  induction q with
  | zero => intro _; exact ⟨fun _ => 0,by simpa using state_zero t,by simp⟩
  | succ q ih =>
    intro hq
    obtain ⟨H,st,lo⟩ := ih (by omega)
    obtain ⟨F,st',_⟩ := sweep_row t hm hnm H st lo m (by rfl)
    rw [← Nat.succ_mul] at st'
    exact ⟨F,st',raise_lower t hm hnm (by omega) F st'⟩

end A332784Height

namespace A332784Height

open A332784Exceptional A332784Transfer BandTransfer

/-- The completed stack, with its minimum height at least n, implies both hypotheses
of the checked transfer, including conservation at every integer column. -/
theorem laws_of_full_stack {m n : ℕ} (t : OrdinaryTiling m n) (hm : 0 < m)
    (H : ℤ → ℤ) (st : State t (n*m) H) (top : ∀ z, (n:ℤ) ≤ H z) :
    Canonical t ∧ Balanced t := by
  classical
  have started (i : Fin n) : t.start i < n*m := by
    simpa [Nat.mul_comm] using t.bounds i 0 hm
  refine ⟨fun i => st.can i (started i), ?_⟩
  have total (b : ℕ) (hb : b < n) (x : ℤ) : ∑ i, (encode t i).cover m b x = 1 := by
    let z := (b:ℤ)*m+x
    have high : (b:ℤ) < H z := lt_of_lt_of_le (by exact_mod_cast hb) (top z)
    obtain ⟨i,_,hi⟩ := (st.levels b z).mp high
    have align : z-b*m=x := by dsimp [z]; ring
    have formula (j : Fin n) := class_iff_cover t j b z
    simp only [align] at formula
    rw [Finset.sum_eq_single i]
    · rw [formula,if_pos hi]
    · intro j _ hji
      rw [formula,if_neg]
      exact fun hj => hji (st.unique b z j i (started j) (started i) hj hi)
    · simp
  intro b hb x
  have cur := total b hb x
  have advance (i : Fin n) := (encode t i).advance (by simp [encode]) m ((b:ℤ)-1) x
  simp only [sub_add_cancel] at advance
  simp_rw [advance] at cur
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at cur
  cases b with
  | zero =>
    have zero (i : Fin n) : (encode t i).cover m (-1) (x+m)=0 := by
      have hs : 0≤(encode t i).startBand := Int.natCast_nonneg _
      simp [Tile.cover,Tile.active,show ¬ (encode t i).startBand ≤ (-1:ℤ) by omega]
    simpa [zero] using cur
  | succ b =>
    have prev := total b (by omega) (x+m)
    simp only [Nat.cast_succ,add_sub_cancel_right] at cur ⊢
    rw [prev] at cur
    simp only [Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one] at *
    linarith


end A332784Height

theorem OMA.solution : type_of% @OMA.S_oeis_a332784.main := by
  apply A332784Transfer.full_of_band_laws
  intro n hn m hm t
  have hnm : n ≤ m := by rcases hm with h|h <;> omega
  have hp : 0 < m := by omega
  obtain ⟨H,st,top⟩ := A332784Height.sweep t hp hnm n (by rfl)
  exact A332784Height.laws_of_full_stack t hp H st top
