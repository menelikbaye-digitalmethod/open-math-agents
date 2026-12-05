import OMAStatements.S_mo_498823
import Mathlib

/-! STATUS: NEW

A counterexample to the doubled version of the balanced perfect-matching question
in MathOverflow 498823. Use a circulant cubic bipartite graph on twelve vertices per
side with offsets 0, 1 and 4. Splicing 299 copies supplies a graph on 3290 vertices
per side with too few ordered six-matching covers to accommodate every row labeling.
The earlier undoubled example in MathOverflow 496317 becomes feasible upon doubling.
An independent paper proof and two alternative counts of the seed covers are available at
https://github.com/Mapika/open-math-agents/tree/f6243f25f24193aa774ff237b99ab183b33c4a2d/research/doubled-balanced-matchings.

The exact seed bound below uses integer digits to count modular matches. Every
genuine cover contributes to a counted pair, so the resulting upper bound suffices.
The argument checks the treatment of the two distinguishable copies for every label.
-/

namespace BalancedSeed

def shift (a : Fin 3) : Fin 12 := if a = 0 then 0 else if a = 1 then 1 else 4

def dst (i : Fin 12) (a : Fin 3) : Fin 12 := i + shift a

def pin (c : Fin 6) : Fin 3 := ⟨c.val / 2, by omega⟩

def Valid (z : Fin 6 → Fin 12 → Fin 3) : Prop :=
  (∀ c, Function.Bijective (fun i => dst i (z c i))) ∧
  (∀ i a, (Finset.univ.filter (fun c => z c i = a)).card = 2)

def Pinned (z : Fin 6 → Fin 12 → Fin 3) : Prop := Valid z ∧ ∀ c, z c 0 = pin c

namespace Pinned
noncomputable instance : Fintype {z // Pinned z} := Fintype.ofFinite _
end Pinned

end BalancedSeed

namespace BalancedSeed

def digit (a : Fin 3) : ℕ := 8 ^ a.val

def code : {n : ℕ} → (Fin n → Fin 3) → ℕ
  | 0, _ => 0
  | n+1, x => digit (x 0) + 512 * code (n := n) (fun i => x i.succ)

private lemma digit_lt (a : Fin 3) : digit a < 512 := by fin_cases a <;> decide
private lemma digit_inj : Function.Injective digit := by decide

theorem code_inj {n : ℕ} : Function.Injective (code (n := n)) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x y h
    change digit (x 0) + 512 * _ = digit (y 0) + 512 * _ at h
    have h0 : digit (x 0) = digit (y 0) := by
      have := congrArg (· % 512) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digit_lt _)] using this
    have hs := ih (show code (fun i : Fin n => x i.succ) = code (fun i => y i.succ) by omega)
    funext i
    exact Fin.cases (digit_inj h0) (fun i => congrFun hs i) i

def destN (i : ℕ) (a : Fin 3) : Fin 12 := Fin.ofNat 12 i + shift a

def enumMatch : ℕ → ℕ → List (Fin 12) → List ℕ
  | 0, _, _ => [0]
  | n+1, row, used => ([0,1,2] : List (Fin 3)).flatMap fun a =>
      if destN row a ∈ used then [] else
        (enumMatch n (row+1) (destN row a :: used)).map (fun tail => digit a + 512*tail)

private theorem mem_enumMatch {n row : ℕ} {used : List (Fin 12)} (x : Fin n → Fin 3)
    (h : Function.Injective (fun i : Fin n => destN (row+i.val) (x i)))
    (hfree : ∀ i, destN (row+i.val) (x i) ∉ used) :
    code x ∈ enumMatch n row used := by
  induction n generalizing row used with
  | zero => simp [code,enumMatch]
  | succ n ih =>
    have eqr (i : Fin n) : row + 1 + i.val = row + i.succ.val := by simp [Fin.val_succ]; omega
    have h0 := hfree 0
    simp only [Fin.val_zero, add_zero] at h0
    rw [enumMatch, List.mem_flatMap]
    have hall : ∀ a : Fin 3, a ∈ ([0,1,2] : List (Fin 3)) := by decide
    refine ⟨x 0, hall _, ?_⟩
    rw [if_neg h0]
    apply List.mem_map.mpr
    refine ⟨_, ih (fun i => x i.succ) ?_ ?_, rfl⟩
    · intro i j hij
      apply Fin.succ_injective
      apply h
      simpa only [← eqr] using hij
    · intro i hi
      rw [eqr, List.mem_cons] at hi
      rcases hi with he | he
      · have hn := @h i.succ 0 (by simpa using he)
        exact (Fin.succ_ne_zero i) hn
      · exact hfree _ he

def pool (a : Fin 3) : List ℕ :=
  (enumMatch 12 0 []).filter (fun x => x % 512 = digit a)

theorem mem_pool (x : Fin 12 → Fin 3)
    (h : Function.Bijective (fun i => dst i (x i))) :
    code x ∈ pool (x 0) := by
  apply List.mem_filter.mpr
  constructor
  · apply mem_enumMatch _ _ (by simp)
    simpa [destN, dst] using h.injective
  · change decide ((digit (x 0) + 512 * _) % 512 = digit (x 0)) = true
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digit_lt _)]

def target : ℕ := (List.replicate 12 146).foldr (fun v acc => v + 512*acc) 0

theorem sum_codes {z : Fin 6 → Fin 12 → Fin 3} (hz : Valid z) :
    ∑ c, code (z c) = target := by
  have hd (i : Fin 12) : ∑ c, digit (z c i) = 146 := by
    rw [← Finset.sum_fiberwise Finset.univ (fun c => z c i) (fun c => digit (z c i))]
    have hf (a : Fin 3) :
        (∑ c ∈ Finset.univ.filter (fun c => z c i = a), digit (z c i)) = 2 * digit a := by
      calc
        _ = ∑ _c ∈ Finset.univ.filter (fun c => z c i = a), digit a := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [(Finset.mem_filter.mp hc).2]
        _ = _ := by simp [hz.2 i a]
    simp_rw [hf]
    decide
  have general (n : ℕ) (x : Fin 6 → Fin n → Fin 3)
      (hx : ∀ i, ∑ c, digit (x c i) = 146) :
      ∑ c, code (x c) = (List.replicate n 146).foldr (fun v acc => v + 512*acc) 0 := by
    induction n with
    | zero => simp [code]
    | succ n ih =>
      simp only [code, Finset.sum_add_distrib, ← Finset.mul_sum, hx, List.replicate_succ,
        List.foldr_cons]
      rw [ih (fun c i => x c i.succ) (fun i => hx i.succ)]
  exact general 12 z hd
end BalancedSeed

namespace BalancedSeed

abbrev Triple := ℕ × ℕ × ℕ

def triples : List Triple :=
  (pool 0).flatMap (fun a => (pool 1).flatMap (fun b => (pool 2).map (fun c => (a,b,c))))

def key (p : Triple) : ℕ := p.1 + p.2.1 + p.2.2

def possibilities : List (Triple × Triple) :=
  triples.flatMap (fun p => (triples.filter (fun q => key p + key q == target)).map (p, ·))


private def encode (z : {z // Pinned z}) : Triple × Triple :=
    ((code (z.1 0),code (z.1 2),code (z.1 4)),(code (z.1 1),code (z.1 3),code (z.1 5)))
private theorem hinj : Function.Injective encode := by
    intro x y h
    have hpack {f g : Fin 6 → ℕ}
        (hh : ((f 0,f 2,f 4),(f 1,f 3,f 5)) = ((g 0,g 2,g 4),(g 1,g 3,g 5))) : f = g := by
      simp only [Prod.mk.injEq] at hh
      funext c
      fin_cases c
      · exact hh.1.1
      · exact hh.2.1
      · exact hh.1.2.1
      · exact hh.2.2.1
      · exact hh.1.2.2
      · exact hh.2.2.2
    have hp := @hpack (fun c => code (x.1 c)) (fun c => code (y.1 c)) h
    exact Subtype.ext (funext fun c => code_inj (congrFun hp c))
private theorem hm (z : {z // Pinned z}) (c : Fin 6) : code (z.1 c) ∈ pool (pin c) := by
    rw [← z.2.2 c]
    exact mem_pool _ (z.2.1.1 c)
private theorem htr (a b c : ℕ) (ha : a ∈ pool 0) (hb : b ∈ pool 1) (hc : c ∈ pool 2) :
      (a,b,c) ∈ triples := by
    rw [triples]
    apply List.mem_flatMap.mpr
    exact ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩
private theorem hmem (z : {z // Pinned z}) : encode z ∈ possibilities := by
    have he := sum_codes z.2.1
    rw [Fin.sum_univ_six] at he
    rw [possibilities]
    apply List.mem_flatMap.mpr
    refine ⟨(encode z).1,htr _ _ _ (hm z 0) (hm z 2) (hm z 4), ?_⟩
    apply List.mem_map.mpr
    refine ⟨(encode z).2,List.mem_filter.mpr ⟨htr _ _ _ (hm z 1) (hm z 3) (hm z 5), ?_⟩,rfl⟩
    simp only [encode, key, beq_iff_eq]
    omega
private theorem injection_bound {α β : Type*} [Fintype α] [DecidableEq β]
    (xs : List β) (f : α → β) (hin : Function.Injective f) (hmem : ∀ a, f a ∈ xs) :
    Fintype.card α ≤ xs.length := by
  classical
  let e (z : α) : xs.toFinset := ⟨f z, List.mem_toFinset.mpr (hmem z)⟩
  have hcard := Fintype.card_le_of_injective e (fun _ _ h => hin (congrArg Subtype.val h))
  exact (hcard.trans_eq (Fintype.card_coe _)).trans (List.toFinset_card_le _)

theorem card_le_possibilities : Fintype.card {z // Pinned z} ≤ possibilities.length :=
  injection_bound possibilities encode hinj hmem
end BalancedSeed

namespace BalancedSeed

private def lowDigit (B k e : ℕ) : ℕ := if e < k then B^e else 0

private theorem decompose_powers (xs : List ℕ) (B k : ℕ) :
    ∃ h, (xs.map (B^·)).sum =
      (xs.map (lowDigit B k)).sum + B^k * (xs.count k + B * h) := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons e xs ih =>
    obtain ⟨h,hh⟩ := ih
    rcases lt_trichotomy e k with lt|eq|gt
    · exact ⟨h, by simp [List.count_cons,lowDigit,lt,ne_of_lt lt,hh,Nat.add_assoc]⟩
    · subst e
      exact ⟨h, by simp [List.count_cons,lowDigit,hh]; ring⟩
    · have p : B^e = B^k * B * B^(e-(k+1)) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      exact ⟨B^(e-(k+1))+h, by
        simp [List.count_cons, lowDigit, not_lt_of_ge gt.le, ne_of_gt gt,hh,p]; ring⟩

theorem packed_digit (xs : List ℕ) {B : ℕ} (small : xs.length < B) (k : ℕ) :
    ((xs.map (B^·)).sum / B^k) % B = xs.count k := by
  have bpos : 0 < B := by omega
  have low : (xs.map (lowDigit B k)).sum < B^k := by
    cases k with
    | zero => simpa [show lowDigit B 0 = fun _ => 0 by funext e; simp [lowDigit]]
    | succ k =>
      have h (s : List ℕ) : (s.map (lowDigit B (k+1))).sum ≤ s.length * B^k := by
        induction s with
        | nil => simp
        | cons x s ih =>
          have le : lowDigit B (k+1) x ≤ B^k := by
            unfold lowDigit
            split_ifs with h
            · exact Nat.pow_le_pow_right bpos (by omega)
            · omega
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
          omega
      exact (h xs).trans_lt (by
        rw [pow_succ, Nat.mul_comm (B^k) B]
        exact Nat.mul_lt_mul_of_pos_right small (pow_pos bpos _))
  obtain ⟨h,hh⟩ := decompose_powers xs B k
  rw [hh,Nat.add_mul_div_left _ _ (pow_pos bpos k),Nat.div_eq_of_lt low,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((List.count_le_length).trans_lt small)]

end BalancedSeed

namespace BalancedSeed
theorem count_le_residue_digits (xs : List ℕ) (m T : ℕ) (hm : 0 < m)
    (hbound : ∀ x ∈ xs, x < 6*m) :
    xs.countP (fun x => x % m = T % m) ≤
      ((List.range 6).map (fun i => xs.count (T%m + i*m))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have rem := ih (fun x hx => hbound x (List.mem_cons_of_mem a hx))
    simp_rw [List.countP_cons,List.count_cons,List.sum_map_add]
    apply Nat.add_le_add rem
    by_cases h : a % m = T % m
    · simp only [h, decide_true, if_true]
      have i : a/m < 6 := (Nat.div_lt_iff_lt_mul hm).2 (hbound a (by simp))
      have eq : a = T%m + a/m*m := by rw [← h, Nat.mod_add_div' a m]
      apply List.le_sum_of_mem
      apply List.mem_map.mpr
      exact ⟨a/m,List.mem_range.mpr i,by simp [eq.symm]⟩
    · simp [h]
end BalancedSeed

namespace BalancedSeed

def packedFactor (m : ℕ) (xs : List ℕ) : ℕ :=
  (xs.map (fun x => 1 <<< (32 * (x%m)))).sum

def packedCount (m T : ℕ) (xs ys zs : List ℕ) : ℕ :=
  let cube := packedFactor m xs * packedFactor m ys * packedFactor m zs
  let packed := cube * cube
  ((List.range 6).map (fun i => (packed >>> (32 * (T%m+i*m))) % (2^32))).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem packed_value :
    packedCount 612097 target (pool 0) (pool 1) (pool 2) = 156856 := by decide +kernel

end BalancedSeed

/- A finite counting obstruction to balanced doubled cubic matchings. -/
namespace MatchingPalette
open Finset
abbrev Slot := Fin 6
abbrev Label := Fin 3
abbrev Word := Slot → Label

def Twice (w : Word) : Prop := ∀ j : Label, (univ.filter fun s => w s = j).card = 2
def normalize (w : Word) : Word := fun s => w s - w 0
def Key := {w : Word // w 0 = 0 ∧ Twice w}
instance : DecidablePred Twice := fun w => inferInstanceAs (Decidable (∀ j : Label, (univ.filter fun s => w s = j).card = 2))
instance : Fintype Key := inferInstanceAs (Fintype {w : Word // w 0 = 0 ∧ Twice w})
instance : DecidableEq Key := Subtype.instDecidableEq
def keyOf (w : Word) (h : Twice w) : Key := ⟨normalize w, sub_self _, fun j => by
  simpa only [normalize, sub_eq_iff_eq_add] using h (j + w 0)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem key_card : Fintype.card Key = 30 := by decide +kernel

theorem rotate_obstruction (w : Word) (h : Twice w) :
    ¬ 3 ≤ (univ.filter fun c => w c + 1 ≤ w c).card := by
  have hh (j : Label) : j + 1 ≤ j ↔ j = 2 := by fin_cases j <;> decide
  simpa only [hh, h 2] using (show ¬ 3 ≤ 2 by decide)

def Balanced {n : ℕ} (words : Fin n → Word) : Prop :=
  ∀ i j, 3 ≤ (univ.filter fun s => words i s ≤ words j s).card

theorem common_start {n : ℕ} (w : Fin n → Word) (h : ∀ i, Twice (w i))
    (bal : Balanced w) (i j : Fin n) (eq : normalize (w i) = normalize (w j)) :
    w i 0 = w j 0 := by
  have step (i j : Fin n) (eq : normalize (w i) = normalize (w j))
      (diff : w i 0 + 1 = w j 0) : False := by
    have r (s : Slot) : w j s = w i s + 1 := by
      have e := congrFun eq s
      change w i s - w i 0 = w j s - w j 0 at e
      rw [← diff] at e
      calc w j s = (w j s - (w i 0 + 1)) + (w i 0 + 1) := by abel
           _ = w i s + 1 := by rw [← e]; abel
    exact rotate_obstruction (w i) (h i) (by simpa only [r] using bal j i)
  have cyc : ∀ a b : Label, a ≠ b → a + 1 = b ∨ b + 1 = a := by decide
  by_contra no
  rcases cyc _ _ no with d | d
  · exact step i j eq d
  · exact step j i eq.symm d

theorem rotated_twice (w : Word) (h : Twice w) (a : Label) :
    Twice (fun s => w s + a) := by
  intro j
  simpa only [eq_sub_iff_add_eq] using h (j-a)

theorem normalize_rotate (w : Word) (a : Label) :
    normalize (fun s => w s + a) = normalize w := by
  funext s
  simp [normalize]

/-- If the number of covers times the number of palettes is less than the number
of cyclic relabelings, some independent cyclic relabeling defeats every cover. -/
theorem bad_relabel {n : ℕ} {C : Type*} [Fintype C]
    (row : C → Fin n → Word) (hrow : ∀ c i, Twice (row c i))
    (small : 3^30 * Fintype.card C < 3^n) :
    ∃ a : Fin n → Label, ∀ c, ¬Balanced (fun i s => row c i s + a i) := by
  classical
  by_contra! no
  let decode : (Key → Label) × C → (Fin n → Label) := fun q i =>
    q.1 (keyOf (row q.2 i) (hrow q.2 i)) - row q.2 i 0
  have surj : Function.Surjective decode := by
    intro a
    obtain ⟨c,bal⟩ := no a
    let k (i : Fin n) := keyOf (row c i) (hrow c i)
    let w (i : Fin n) (s : Slot) := row c i s + a i
    have starts (i j : Fin n) (he : k i = k j) : w i 0 = w j 0 := by
      apply common_start w (fun i => rotated_twice _ (hrow c i) _) bal
      simpa only [w,normalize_rotate,k,keyOf] using congrArg Subtype.val he
    let palette (u : Key) : Label :=
      if hx : ∃ i, k i = u then w hx.choose 0 else 0
    refine ⟨(palette,c), ?_⟩
    funext i
    have hx : ∃ j, k j = k i := ⟨i,rfl⟩
    have hp : palette (k i) = w i 0 := by
      dsimp only [palette]
      rw [dif_pos hx]
      exact starts _ _ hx.choose_spec
    change palette (k i) - row c i 0 = a i
    rw [hp]
    dsimp only [w]
    abel
  have bound := Fintype.card_le_of_surjective decode surj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,key_card] at bound
  omega
end MatchingPalette

/- Apply the cyclic-labeling obstruction to the registered universal statement. -/
namespace MatchingPalette
open Finset

def Regular {n : ℕ} (dst : Fin n → Label → Fin n) : Prop :=
  ∀ r, (univ.filter fun e : Fin n × Label => dst e.1 e.2 = r).card = 3

def IsCover {n : ℕ} (dst : Fin n → Label → Fin n) (w : Fin n → Word) : Prop :=
  (∀ i, Twice (w i)) ∧ ∀ s, Function.Bijective fun i => dst i (w i s)

private theorem copies_twice (e : Slot ≃ Label × Bool) : Twice (fun s => (e s).1) := by
  classical
  intro j
  have eF : (univ.filter fun s => (e s).1 = j) =
      univ.image (fun b : Bool => e.symm (j,b)) := by
    ext s
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      refine ⟨(e s).2,?_⟩
      apply e.injective
      rw [Equiv.apply_symm_apply, ← h]
    · rintro ⟨b,rfl⟩
      simp
  rw [eF,card_image_of_injective _ (fun x y h => by
    simpa using congrArg Prod.snd (e.symm.injective h))]
  decide

theorem regular_relabel {n : ℕ} (dst : Fin n → Label → Fin n) (hd : Regular dst)
    (a : Fin n → Label) : Regular (fun i j => dst i (j-a i)) := by
  intro r
  let f : Fin n × Label ≃ Fin n × Label := {
    toFun := fun p => (p.1,p.2 + a p.1)
    invFun := fun p => (p.1,p.2 - a p.1)
    left_inv := fun ⟨_,_⟩ => by simp
    right_inv := fun ⟨_,_⟩ => by simp }
  have h := congrArg Finset.card (Finset.map_filter (s := univ) (f := f)
    (p := fun z : Fin n × Label => dst z.1 z.2 = r))
  simpa only [card_map,map_univ_equiv,Function.comp_def,f,Equiv.coe_fn_symm_mk,hd r] using h.symm

theorem not_main_of_small {n : ℕ} {C : Type*} [Fintype C]
    (dst : Fin n → Label → Fin n) (hd : Regular dst) (row : C → Fin n → Word)
    (hrow : ∀ c i, Twice (row c i))
    (complete : ∀ w, IsCover dst w → ∃ c, row c = w)
    (small : 3^30 * Fintype.card C < 3^n) :
    ¬ (type_of% @OMA.S_mo_498823.main) := by
  classical
  intro main
  obtain ⟨a,bad⟩ := bad_relabel row hrow small
  obtain ⟨edge,bij,bal⟩ := main n 3 (fun i j => dst i (j-a i)) (regular_relabel dst hd a)
  let w (i : Fin n) (s : Slot) := (edge i s).1 - a i
  have cover : IsCover dst w := by
    refine ⟨fun i => ?_,bij⟩
    change Twice (fun s => (edge i s).1 - a i)
    simpa only [sub_eq_add_neg] using rotated_twice _ (copies_twice (edge i)) (-a i)
  obtain ⟨c,hc⟩ := complete w cover
  apply bad c
  simpa only [Balanced,hc,w,sub_add_cancel] using bal
theorem not_main_of_card {n : ℕ} (dst : Fin n → Label → Fin n) (hd : Regular dst)
    (small : 3^30 * Nat.card {w : Fin n → Word // IsCover dst w} < 3^n) :
    ¬ (type_of% @OMA.S_mo_498823.main) := by
  classical
  let C := {w : Fin n → Word // IsCover dst w}
  let : Fintype C := Fintype.ofFinite C
  exact not_main_of_small dst hd (fun c : C => c.val) (fun c => c.property.1)
    (fun w hw => ⟨⟨w,hw⟩,rfl⟩) (by simpa only [Nat.card_eq_fintype_card] using small)

end MatchingPalette

/- Reindex the two vertex parts independently when they are arbitrary finite types. -/
namespace MatchingPalette
open Finset

theorem not_main_of_finite_parts {L R C : Type*} [Fintype L] [Fintype R] [Fintype C]
    [DecidableEq R] (same : Fintype.card L = Fintype.card R)
    (dst : L → Label → R) (degree : ∀ r, (univ.filter fun e : L × Label => dst e.1 e.2 = r).card = 3)
    (row : C → L → Word) (hrow : ∀ c i, Twice (row c i))
    (complete : ∀ w : L → Word, (∀ i, Twice (w i)) →
      (∀ s, Function.Bijective fun i => dst i (w i s)) → ∃ c, row c = w)
    (small : 3^30 * Fintype.card C < 3^(Fintype.card L)) :
    ¬ (type_of% @OMA.S_mo_498823.main) := by
  classical
  let n := Fintype.card L
  let e : L ≃ Fin n := Fintype.equivFin _
  let f : R ≃ Fin n := (Fintype.equivFin R).trans (finCongr same.symm)
  let dst' (i : Fin n) (j : Label) := f (dst (e.symm i) j)
  let row' (c : C) (i : Fin n) := row c (e.symm i)
  refine not_main_of_small dst' ?_ row' (fun c i => hrow c (e.symm i)) ?_ small
  · intro r
    let g := e.prodCongr (Equiv.refl Label)
    have h := congrArg Finset.card (Finset.map_filter (s := univ) (f := g)
      (p := fun z : L × Label => dst z.1 z.2 = f.symm r))
    simp only [card_map,map_univ_equiv,Function.comp_def,degree] at h
    have q : ∀ z : Fin n × Label, dst' z.1 z.2 = r ↔ dst (g.symm z).1 (g.symm z).2 = f.symm r := by
      intro z
      exact f.eq_symm_apply.symm
    simpa only [q] using h.symm
  · intro w hw
    let v (i : L) := w (e i)
    have bij (s : Slot) : Function.Bijective fun i => dst i (v i s) := by
      have h := f.symm.bijective.comp ((hw.2 s).comp e.bijective)
      simpa only [Function.comp_def, dst', Equiv.symm_apply_apply, v] using h
    obtain ⟨c,hc⟩ := complete v (fun i => hw.1 (e i)) bij
    exact ⟨c, funext fun i => by simpa only [row',v,Equiv.apply_symm_apply] using congrFun hc (e.symm i)⟩
end MatchingPalette

/- Gluing and restricting perfect matchings at a three-edge cut. -/
namespace MatchingSplice
open Function
variable {L R H K : Type}

def route (g : L → Option R) (cross : L → K) (inside : H → K) : L ⊕ H → R ⊕ K
  | .inl l => match g l with
    | some r => .inl r
    | none => .inr (cross l)
  | .inr h => .inr (inside h)

theorem route_bij (g : L ≃ Option R) (h : Option H ≃ K) :
    Bijective (route g (fun _ => h none) (fun i => h (some i))) := by
  constructor
  · rintro (u|u) (v|v) e
    · congr 1
      apply g.injective
      cases a : g u <;> cases b : g v <;> simp_all [route]
    · cases a : g u <;> simp [route,a] at e
    · cases a : g v <;> simp [route,a] at e
    · simpa [route] using e
  · rintro (r|k)
    · exact ⟨.inl (g.symm (some r)), by simp [route]⟩
    · obtain ⟨i, rfl⟩ := h.surjective k
      cases i with
      | none => exact ⟨.inl (g.symm none), by simp [route]⟩
      | some i => exact ⟨.inr i, rfl⟩

theorem original_bij [Fintype L] [Fintype R] {g : L → Option R}
    {cross : L → K} {inside : H → K} (cards : Fintype.card L = Fintype.card (Option R))
    (good : Bijective (route g cross inside)) : Bijective g := by
  classical
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨?_, cards⟩
  intro x
  cases x with
  | some r =>
    obtain ⟨u, hu⟩ := good.2 (.inl r)
    cases u with
    | inr h => simp [route] at hu
    | inl l =>
      cases e : g l with
      | none => simp [route,e] at hu
      | some s => exact ⟨l, by simpa [e] using congrArg some (Sum.inl.inj (by simpa [route,e] using hu : (Sum.inl s : R ⊕ K) = .inl r))⟩
  | none =>
    by_contra! hn
    let f (l : L) : R := (g l).get (Option.isSome_iff_ne_none.mpr (hn l))
    have spec (l : L) : g l = some (f l) := by
      cases e : g l <;> simp_all [f]
    have inj : Injective f := by
      intro u v e
      apply Sum.inl.inj (β := H)
      apply good.1
      simp [route,spec,e]
    have := Fintype.card_le_of_injective f inj
    simp at cards
    omega

noncomputable def crossing {g : L → Option R} (hg : Bijective g) : L :=
  (Equiv.ofBijective g hg).symm none

theorem crossing_spec {g : L → Option R} (hg : Bijective g) : g (crossing hg) = none :=
  (Equiv.ofBijective g hg).apply_symm_apply _

theorem seed_bij [Fintype H] [Fintype K] {g : L → Option R} {cross : L → K} {inside : H → K}
    (cards : Fintype.card (Option H) = Fintype.card K) (hg : Bijective g)
    (good : Bijective (route g cross inside)) :
    Bijective (fun o : Option H => o.elim (cross (crossing hg)) inside) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨?_, cards⟩
  intro k
  obtain ⟨u,hu⟩ := good.2 (.inr k)
  cases u with
  | inr h => exact ⟨some h, Sum.inr.inj hu⟩
  | inl l =>
    cases e : g l with
    | some r => simp [route,e] at hu
    | none =>
      have eq : crossing hg = l := hg.1 ((crossing_spec _).trans e.symm)
      exact ⟨none, by simpa [eq] using (Sum.inr.inj (by simpa [route,e] using hu : (Sum.inr (cross l) : R ⊕ K) = .inr k))⟩
end MatchingSplice

namespace MatchingSplice
open Function Finset
abbrev Slot := Fin 6
abbrev Label := Fin 3
abbrev Ports (L R : Type) := Label → (L ≃ R)
def Good {L R} (E : Ports L R) (z : Slot → L → Label) : Prop :=
  (∀ c, Bijective fun i => E (z c i) i) ∧
  ∀ i j, (univ.filter fun c => z c i = j).card = 2
abbrev Covers {L R} (E : Ports L R) := {z // Good E z}

def seedPort (a : Label) : Fin 12 ≃ Fin 12 := Equiv.addRight (BalancedSeed.shift a)
def seedOpt (a : Label) : Option (Fin 11) ≃ Fin 12 := (finSuccEquiv 11).symm.trans (seedPort a)

noncomputable def attach {L R} (E : Ports L (Option R)) : Ports (L ⊕ Fin 11) (R ⊕ Fin 12) :=
  fun a => Equiv.ofBijective _ (route_bij (E a) (seedOpt a))

section
variable {L R : Type} [Fintype L] [Fintype R] (E : Ports L (Option R))
variable (z : Covers (attach E))
def leftWords : Slot → L → Label := fun c l => z.1 c (.inl l)
def oldMatch (c : Slot) : L → Option R := fun l => E (leftWords E z c l) l

theorem glued (c : Slot) :
    Bijective (route (oldMatch E z c) (fun l => seedOpt (leftWords E z c l) none)
      (fun h => seedOpt (z.1 c (.inr h)) (some h))) := by
  convert z.2.1 c using 1
  funext v
  cases v <;> rfl

theorem oldMatch_bij (c : Slot) : Bijective (oldMatch E z c) :=
  original_bij (Fintype.card_congr (E 0)) (glued E z c)
def oldCover : Covers E := ⟨leftWords E z, oldMatch_bij E z, fun l j => z.2.2 (.inl l) j⟩

noncomputable def exitWord (o : Covers E) (c : Slot) : Label :=
  o.1 c (crossing (o.2.1 c))

theorem exit_spec (o : Covers E) (c : Slot) (j : Label) :
    exitWord E o c = j ↔ o.1 c ((E j).symm none) = j := by
  let x := crossing (o.2.1 c)
  have hx : E (o.1 c x) x = none := crossing_spec (o.2.1 c)
  change o.1 c x = j ↔ _
  constructor
  · intro h
    rw [h] at hx
    have hx' : (E j).symm none = x := by rw [← hx, Equiv.symm_apply_apply]
    rwa [hx']
  · intro h
    have hx' : x = (E j).symm none := (o.2.1 c).injective (by
      change E (o.1 c x) x = E (o.1 c ((E j).symm none)) ((E j).symm none)
      simp [h,hx])
    rwa [hx']

theorem exit_twice (o : Covers E) (j : Label) :
    (univ.filter fun c => exitWord E o c = j).card = 2 := by
  simpa only [exit_spec] using o.2.2 ((E j).symm none) j

noncomputable def seedWords (c : Slot) : Fin 12 → Label := Fin.cases
  (exitWord E (oldCover E z) c) (fun i => z.1 c (.inr i))

theorem seed_valid : BalancedSeed.Valid (seedWords E z) := by
  constructor
  · intro c
    have b := seed_bij (H := Fin 11) (K := Fin 12) (by decide)
      (oldMatch_bij E z c) (glued E z c)
    convert b.comp (finSuccEquiv 11).bijective using 1
    funext i
    refine Fin.cases ?_ (fun t => ?_) i <;> simp [seedWords,seedOpt,seedPort,BalancedSeed.dst,Function.comp_def]
    rfl
  · intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · exact exit_twice E _
    · exact z.2.2 (.inr t)

noncomputable def reorder (o : Covers E) : Equiv.Perm Slot := by
  classical
  let e (j : Label) : {c // BalancedSeed.pin c = j} ≃ {c // exitWord E o c = j} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, exit_twice]
      fin_cases j <;> decide)
  exact Equiv.ofFiberEquiv e

theorem reorder_spec (o : Covers E) (c : Slot) :
    exitWord E o (reorder E o c) = BalancedSeed.pin c := Equiv.ofFiberEquiv_map _ _

noncomputable def pinnedCover : {w // BalancedSeed.Pinned w} :=
  let e := reorder E (oldCover E z)
  ⟨fun c => seedWords E z (e c), by
    refine ⟨⟨fun c => (seed_valid E z).1 (e c), ?_⟩, fun c => reorder_spec E _ c⟩
    intro i j
    classical
    have hh := (seed_valid E z).2 i j
    have eq : (univ.filter fun c => seedWords E z (e c) i = j).card =
        (univ.filter fun c => seedWords E z c i = j).card :=
      Finset.card_bij' (fun c _ => e c) (fun c _ => e.symm c)
        (by simp) (by simp) (by simp) (by simp)
    exact eq.trans hh⟩

theorem pair_inj : Injective (fun z : Covers (attach E) => (oldCover E z, pinnedCover E z)) := by
  rintro z w he
  have ho := congrArg Prod.fst he
  have hp := congrArg Prod.snd he
  change oldCover E z = oldCover E w at ho
  change pinnedCover E z = pinnedCover E w at hp
  apply Subtype.ext
  funext c l
  cases l with
  | inl l => exact congrFun (congrFun (congrArg Subtype.val ho) c) l
  | inr l =>
    let i := (reorder E (oldCover E z)).symm c
    have hh := congrFun (congrFun (congrArg Subtype.val hp) i) l.succ
    change z.1 (reorder E (oldCover E z) i) (.inr l) = w.1 (reorder E (oldCover E w) i) (.inr l) at hh
    rw [← ho] at hh
    simpa [i] using hh

end
end MatchingSplice

namespace MatchingSplice
open Function Finset

def transport {L R L' R'} (E : Ports L R) (p : L' ≃ L) (q : R ≃ R') : Ports L' R' :=
  fun a => (p.trans (E a)).trans q

def transportCovers {L R L' R'} (E : Ports L R) (p : L' ≃ L) (q : R ≃ R') :
    Covers E ≃ Covers (transport E p q) where
  toFun z := ⟨fun c i => z.1 c (p i), fun c => q.bijective.comp ((z.2.1 c).comp p.bijective),
    fun i => z.2.2 (p i)⟩
  invFun z := ⟨fun c i => z.1 c (p.symm i), fun c => by
    have h := q.symm.bijective.comp ((z.2.1 c).comp p.symm.bijective)
    simpa [Function.comp_def,transport] using h, fun i => z.2.2 (p.symm i)⟩
  left_inv z := by ext c i; simp
  right_inv z := by ext c i; simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem chain (bound : Nat.card {z // BalancedSeed.Pinned z} ≤ 156856) (k : ℕ) :
    ∃ E : Ports (Fin (11*k+1)) (Option (Fin (11*k))),
      Nat.card (Covers E) ≤ 90 * 156856^k := by
  classical
  induction k with
  | zero =>
    let E : Ports (Fin 1) (Option (Fin 0)) := fun _ => finSuccEquiv 0
    refine ⟨E, ?_⟩
    let W := {w : Slot → Label // ∀ j, (univ.filter fun c => w c = j).card = 2}
    have hw : Fintype.card W = 90 := by decide +kernel
    let f : Covers E → W := fun z => ⟨fun c => z.1 c 0, z.2.2 0⟩
    have hi : Injective f := by
      intro z w e
      apply Subtype.ext
      funext c i
      have h := congrFun (congrArg Subtype.val e) c
      fin_cases i
      exact h
    simpa only [pow_zero,mul_one, ← hw, ← Nat.card_eq_fintype_card] using
      Nat.card_le_card_of_injective f hi
  | succ k ih =>
    obtain ⟨E,he⟩ := ih
    let A := attach E
    let p : Fin (11*(k+1)+1) ≃ Fin (11*k+1) ⊕ Fin 11 :=
      Fintype.equivOfCardEq (by simp; omega)
    let q : Fin (11*k) ⊕ Fin 12 ≃ Option (Fin (11*(k+1))) :=
      Fintype.equivOfCardEq (by simp; omega)
    refine ⟨transport A p q, ?_⟩
    rw [← Nat.card_congr (transportCovers A p q)]
    have h := Nat.card_le_card_of_injective _ (pair_inj E)
    rw [Nat.card_prod] at h
    exact h.trans ((Nat.mul_le_mul he bound).trans_eq (by ring))

theorem small_graph (bound : Nat.card {z // BalancedSeed.Pinned z} ≤ 156856) :
    ∃ E : Ports (Fin 3290) (Option (Fin 3289)),
       3^30 * Nat.card (Covers E) < 3^3290 := by
  obtain ⟨E,h⟩ := chain bound 299
  exact ⟨E,(Nat.mul_le_mul_left _ h).trans_lt (by decide +kernel)⟩
end MatchingSplice

/- A port permutation for each label supplies the right-degree hypothesis. -/
namespace MatchingSplice
open Finset
theorem not_main_of_cover_count {L R : Type} [Fintype L] [Fintype R] (E : Ports L R)
    (small : 3^30 * Nat.card (Covers E) < 3^(Fintype.card L)) :
    ¬ (type_of% @OMA.S_mo_498823.main) := by
  classical
  let : Fintype (Covers E) := Fintype.ofFinite _
  refine MatchingPalette.not_main_of_finite_parts (C := Covers E) (Fintype.card_congr (E 0))
    (fun i j => E j i) ?_ (fun c i s => c.1 s i) (fun c i => c.2.2 i) ?_ ?_
  · intro r
    let g (j : Label) := ((E j).symm r, j)
    have h : (univ.filter fun e : L × Label => E e.2 e.1 = r) = univ.image g := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hz
        refine ⟨z.2,?_⟩
        apply Prod.ext
        · exact ((E z.2).eq_symm_apply.mpr hz).symm
        · rfl
      · rintro ⟨j,hj⟩
        rw [← hj]
        exact (E j).apply_symm_apply _
    rw [h,card_image_of_injective _ (show Function.Injective g from fun x y he => congrArg Prod.snd he)]
    simp
  · intro w hw hb
    exact ⟨⟨(fun s i => w i s),hb,hw⟩,rfl⟩
  · simpa only [Nat.card_eq_fintype_card] using small
end MatchingSplice

namespace BalancedSeed

def part (m : ℕ) (p : Triple) : ℕ := p.1 % m + p.2.1 % m + p.2.2 % m

def exps (m : ℕ) : List ℕ :=
  triples.flatMap (fun p => triples.map (fun q => part m p + part m q))


private lemma part_mod (m : ℕ) (p : Triple) : part m p % m = key p % m := by
  simp [part, key, Nat.add_mod]

theorem survivors (m : ℕ) : possibilities.length ≤
    (exps m).countP (fun x => x % m = target % m) := by
  simp only [possibilities, List.length_flatMap, List.length_map, exps, List.countP_flatMap,
    Function.comp_def, List.countP_map]
  apply List.sum_le_sum
  intro p hp
  rw [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro q hq he
  simp only [beq_iff_eq] at he
  simp only [decide_eq_true_eq]
  calc
    _ = (part m p % m + part m q % m) % m := Nat.add_mod _ _ _
    _ = _ := by rw [part_mod, part_mod, ← Nat.add_mod, he]

theorem bounded_exps (m : ℕ) (hm : 0 < m) : ∀ x ∈ exps m, x < 6*m := by
  intro x hx
  unfold exps at hx
  obtain ⟨p,_,hpair⟩ := List.mem_flatMap.mp hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hpair
  unfold part
  have := Nat.mod_lt p.1 hm
  have := Nat.mod_lt p.2.1 hm
  have := Nat.mod_lt p.2.2 hm
  have := Nat.mod_lt q.1 hm
  have := Nat.mod_lt q.2.1 hm
  have := Nat.mod_lt q.2.2 hm
  omega

private lemma len_trips (x y z : List ℕ) :
    (x.flatMap (fun a => y.flatMap (fun b => z.map (fun c => (a,b,c))))).length =
      x.length*y.length*z.length := by
  simp [List.length_flatMap, List.map_const', Nat.mul_assoc]

theorem exps_length (m : ℕ) : (exps m).length < 2^32 := by
  have h : triples.length = 53428 := by
    rw [triples, len_trips]
    decide +kernel
  simp only [exps, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
    smul_eq_mul, h]
  decide

private lemma sum_flat {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  rw [List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

theorem factor_eq (m : ℕ) (x : List ℕ) : packedFactor m x =
    (x.map (fun a => (2^32 : ℕ)^(a%m))).sum := by
  simp only [packedFactor, Nat.shiftLeft_eq, one_mul, pow_mul]

private lemma prod_trips (B m : ℕ) (x y z : List ℕ) :
    ((x.flatMap (fun a => y.flatMap (fun b => z.map (fun c => (a,b,c))))).map
      (fun p => B^(part m p))).sum =
    (x.map (fun a => B^(a%m))).sum * (y.map (fun b => B^(b%m))).sum *
      (z.map (fun c => B^(c%m))).sum := by
  simp only [List.map_flatMap, sum_flat, List.map_map, Function.comp_def, part, pow_add]
  simp only [mul_assoc, List.sum_map_mul_left]
  simp only [← mul_assoc, List.sum_map_mul_right]

theorem exps_eval (m : ℕ) :
    ((exps m).map (fun x => (2^32 : ℕ)^x)).sum =
      (packedFactor m (pool 0)*packedFactor m (pool 1)*packedFactor m (pool 2))^2 := by
  rw [exps, List.map_flatMap, sum_flat]
  simp only [List.map_map, Function.comp_def, pow_add, List.sum_map_mul_left,
    List.sum_map_mul_right, ← sq]
  rw [triples, prod_trips]
  simp only [factor_eq]

end BalancedSeed

namespace BalancedSeed

private theorem pack_upper (m : ℕ) (hm : 0 < m) :
    possibilities.length ≤ packedCount m target (pool 0) (pool 1) (pool 2) := by
  apply (survivors m).trans
  apply (count_le_residue_digits (exps m) m target hm (bounded_exps _ hm)).trans_eq
  unfold packedCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [← packed_digit (exps m) (exps_length m) _, exps_eval, sq, Nat.shiftRight_eq_div_pow,
    pow_mul]

theorem pinned_card : Fintype.card {z // Pinned z} ≤ 156856 :=
  card_le_possibilities.trans ((pack_upper 612097 (by decide)).trans_eq packed_value)

end BalancedSeed

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498823.main) := by
  obtain ⟨E, small⟩ := MatchingSplice.small_graph (by
    simpa only [Nat.card_eq_fintype_card] using BalancedSeed.pinned_card)
  exact MatchingSplice.not_main_of_cover_count E (by simpa only [Fintype.card_fin] using small)
