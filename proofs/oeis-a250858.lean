import OMAStatements.S_oeis_a250858
import Mathlib

/-!
Proof of the conjectures of OEIS A250858 for the counting functions `topWays`, `extras`,
`layer` and `a` of the statement.

`topWays n s e` is a walk count on 16 states with a loop at every state. Writing
`topWays n s e = Sum_{k < 7} tw58 s e k * choose n k` with an explicit Newton table `tw58`
(packed in base 256 in `twBig58`), the induction step is Pascal's rule plus the finite check
`Sum_t [stepOK s t] tw58 t e k = tw58 s e k + tw58 s e (k + 1)`, verified by the kernel.
This gives `layer n 0 u` as an explicit polynomial in `n` for `u < 4`. The closed forms of
`extras n w` for `w < 4` (binomial coefficients) then give `layer n h u` for `h <= 5`, and the sum
over `u` is Hardin's sextic. The recurrence and the generating function follow.
-/

namespace OMA.Helpers

open OMA.S_oeis_a250858

/-- Newton coefficients of the walk counts, packed in base 256. -/
def twBig58 : ℕ :=
  426004096906348104822022259383788929555454135640052985497481613096970325437281976891890246071728963832595187686654825473403642630387381968922741703101791804031628857586778184746217439081750011789275380176450922695899156829598440823427295738190273422638356638918908592786798644858801172171722694073515865273492349056849764935803768010126314806134812237996926279118821275519985590561732023428604503779878029353118890387875832753552274581776933327249516333640114876457777215168425513146100306238598964745799096848180955586068575504883068284480880111087798454031770803586919166181790865708895426372832772804272933947916062654258335294070693987232413587213471275098196519865232941834905021065014867333736473569706957693951008055590608637950835153598228304745183487809338312535274414960133950485208303413116510508230695888993148102929409600387516600593902594944852106449088063341023862559207717698947690733377416542837830496787522490539761269864655940217762469516839256661051020266289802495800695072845159420384658722039578808350256754242090562481749155638501349546272784330943143035867459313563452383902374921490044811429648628958969876672867443646136826463536098647433661251679675003235461345705764339927713634149252547587117026014608185003453997970097264210295721685773781757766999986963196830547786533707320441108258702267535484954198203996724532824665440571254695936762532181782150712424923078983643500969628885572507133321727715014605742471536161140359617340060680133595449599013183078251855767537658717962930397541673400953716219616902457763348232498316805762580630235465620005555631242933673170378766106457443004637412605423655008838280013177666584246692800144047330538728181688385858830007930323925871031524013608844831178723846761953709172293875711536076248499224170021275766868990704685374534133926303025979421884417

/-- The Newton coefficient `k` of `topWays n s e`. -/
def tw58 (s e k : ℕ) : ℕ := if k < 7 then twBig58 / 2 ^ (8 * (49 * s + 7 * e + k)) % 256 else 0

theorem tw_base58 : ∀ s < 16, ∀ e < 7, tw58 s e 0 = if s / 4 = e then 1 else 0 := by
  decide +kernel

theorem tw_step58 : ∀ s < 16, ∀ e < 7, ∀ k < 7,
    (∑ t ∈ Finset.range 16, if stepOK s t = true then tw58 t e k else 0) =
      tw58 s e k + tw58 s e (k + 1) := by
  decide +kernel

theorem pascal58 (g : ℕ → ℕ) (hg : g 7 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range 7, (g k : ℚ) * ((n + 1).choose k : ℚ) =
      ∑ k ∈ Finset.range 7, ((g k + g (k + 1) : ℕ) : ℚ) * (n.choose k : ℚ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Nat.choose_succ_succ' n 0, Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2,
    Nat.choose_succ_succ' n 3, Nat.choose_succ_succ' n 4, Nat.choose_succ_succ' n 5, hg]
  push_cast
  rw [Nat.choose_zero_right, Nat.choose_zero_right]
  ring

theorem swap58 (s : ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) :
    (∑ t ∈ Finset.range 16, if stepOK s t = true then
        ∑ k ∈ Finset.range 7, (f t k : ℚ) * (n.choose k : ℚ) else 0) =
      ∑ k ∈ Finset.range 7, ((∑ t ∈ Finset.range 16,
        if stepOK s t = true then f t k else 0 : ℕ) : ℚ) * (n.choose k : ℚ) := by
  calc (∑ t ∈ Finset.range 16, if stepOK s t = true then
        ∑ k ∈ Finset.range 7, (f t k : ℚ) * (n.choose k : ℚ) else 0)
      = ∑ t ∈ Finset.range 16, ∑ k ∈ Finset.range 7,
          if stepOK s t = true then (f t k : ℚ) * (n.choose k : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp
    _ = ∑ k ∈ Finset.range 7, ∑ t ∈ Finset.range 16,
          if stepOK s t = true then (f t k : ℚ) * (n.choose k : ℚ) else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp

theorem tw_closed58 (n : ℕ) : ∀ s < 16, ∀ e < 7,
    topWays n s e = ∑ k ∈ Finset.range 7, (tw58 s e k : ℚ) * (n.choose k : ℚ) := by
  induction n with
  | zero =>
    intro s hs e he
    rw [topWays, Finset.sum_range_succ', tw_base58 s hs e he]
    simp [Nat.choose_zero_succ]
  | succ n ih =>
    intro s hs e he
    rw [topWays, pascal58 (tw58 s e) (by simp [tw58]) n]
    rw [Finset.sum_congr rfl fun t ht => by rw [ih t (Finset.mem_range.1 ht) e he]]
    rw [swap58 s (fun t k => tw58 t e k) n]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [tw_step58 s hs e he k (Finset.mem_range.1 hk)]

/-- Newton coefficients of `layer n 0 u`, packed in base 256. -/
def l0Big58 : ℕ := 2147702847353661425897062711948792697228408952804407756648555547152

def l058 (u k : ℕ) : ℕ := l0Big58 / 2 ^ (8 * (7 * u + k)) % 256

theorem l0_val58 : ∀ u < 4, ∀ k < 7,
    ∑ s ∈ Finset.range 16, tw58 s (s / 4 + u) k = l058 u k := by
  decide +kernel

theorem lay0_newton58 (n u : ℕ) (hu : u < 4) :
    layer n 0 u = ∑ k ∈ Finset.range 7, (l058 u k : ℚ) * (n.choose k : ℚ) := by
  rw [layer]
  rw [Finset.sum_congr rfl fun s hs =>
    tw_closed58 n s (Finset.mem_range.1 hs) (s / 4 + u) (by
      have := Finset.mem_range.1 hs
      omega)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_mul, ← l0_val58 u hu k (Finset.mem_range.1 hk)]
  push_cast
  rfl

theorem choose_q58 (n : ℕ) :
    ((n.choose 1 : ℕ) : ℚ) = n ∧
    ((n.choose 2 : ℕ) : ℚ) = n * (n - 1) / 2 ∧
    ((n.choose 3 : ℕ) : ℚ) = n * (n - 1) * (n - 2) / 6 ∧
    ((n.choose 4 : ℕ) : ℚ) = n * (n - 1) * (n - 2) * (n - 3) / 24 ∧
    ((n.choose 5 : ℕ) : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 ∧
    ((n.choose 6 : ℕ) : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    rw [Nat.choose_succ_succ' n 0, Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2,
      Nat.choose_succ_succ' n 3, Nat.choose_succ_succ' n 4, Nat.choose_succ_succ' n 5]
    push_cast
    rw [h1, h2, h3, h4, h5, h6, Nat.choose_zero_right]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem lay0_58 (n : ℕ) :
    layer n 0 0 = (1 / 6 : ℚ) * (n : ℚ) ^ 3 + (2 : ℚ) * (n : ℚ) ^ 2 + (47 / 6 : ℚ) * (n : ℚ) + (16 : ℚ) ∧
    layer n 0 1 = (1 / 6 : ℚ) * (n : ℚ) ^ 4 + (13 / 6 : ℚ) * (n : ℚ) ^ 3 + (28 / 3 : ℚ) * (n : ℚ) ^ 2 + (58 / 3 : ℚ) * (n : ℚ) ∧
    layer n 0 2 = (1 / 12 : ℚ) * (n : ℚ) ^ 5 + (5 / 4 : ℚ) * (n : ℚ) ^ 4 + (73 / 12 : ℚ) * (n : ℚ) ^ 3 + (55 / 4 : ℚ) * (n : ℚ) ^ 2 + (35 / 6 : ℚ) * (n : ℚ) ∧
    layer n 0 3 = (1 / 36 : ℚ) * (n : ℚ) ^ 6 + (5 / 12 : ℚ) * (n : ℚ) ^ 5 + (41 / 18 : ℚ) * (n : ℚ) ^ 4 + (71 / 12 : ℚ) * (n : ℚ) ^ 3 + (205 / 36 : ℚ) * (n : ℚ) ^ 2 + (5 / 3 : ℚ) * (n : ℚ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := choose_q58 n
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [lay0_newton58 n _ (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, l058, l0Big58, Nat.reduceMul,
      Nat.reduceAdd, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.choose_zero_right]
    rw [h1, h2, h3, h4, h5, h6]
    push_cast
    ring

theorem ext58 (n : ℕ) : extras n 0 = 1 ∧ extras n 1 = (n : ℚ) ∧
    extras n 2 = (n : ℚ) * ((n : ℚ) + 1) / 2 ∧
    extras n 3 = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 6 := by
  induction n with
  | zero => simp [extras]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    simp only [extras, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
      Nat.sub_self, h0, h1, h2, h3]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem layS58 (n h u : ℕ) : layer n (h + 1) u =
    ((4 - u : ℕ) : ℚ) * ∑ v ∈ Finset.range (u + 1), layer n h v * extras n (u - v) := by
  rw [layer]

theorem lay1_58 (n : ℕ) :
    layer n 1 0 = (2 / 3 : ℚ) * (n : ℚ) ^ 3 + (8 : ℚ) * (n : ℚ) ^ 2 + (94 / 3 : ℚ) * (n : ℚ) + (64 : ℚ) ∧
    layer n 1 1 = (1 : ℚ) * (n : ℚ) ^ 4 + (25 / 2 : ℚ) * (n : ℚ) ^ 3 + (103 / 2 : ℚ) * (n : ℚ) ^ 2 + (106 : ℚ) * (n : ℚ) ∧
    layer n 1 2 = (2 / 3 : ℚ) * (n : ℚ) ^ 5 + (9 : ℚ) * (n : ℚ) ^ 4 + (122 / 3 : ℚ) * (n : ℚ) ^ 3 + (90 : ℚ) * (n : ℚ) ^ 2 + (83 / 3 : ℚ) * (n : ℚ) ∧
    layer n 1 3 = (2 / 9 : ℚ) * (n : ℚ) ^ 6 + (13 / 4 : ℚ) * (n : ℚ) ^ 5 + (593 / 36 : ℚ) * (n : ℚ) ^ 4 + (165 / 4 : ℚ) * (n : ℚ) ^ 3 + (1145 / 36 : ℚ) * (n : ℚ) ^ 2 + (7 : ℚ) * (n : ℚ) := by
  obtain ⟨p0, p1, p2, p3⟩ := lay0_58 n
  obtain ⟨e0, e1, e2, e3⟩ := ext58 n
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [layS58 n 0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
      Nat.sub_self, p0, p1, p2, p3, e0, e1, e2, e3]
    push_cast
    ring

theorem lay2_58 (n : ℕ) :
    layer n 2 0 = (8 / 3 : ℚ) * (n : ℚ) ^ 3 + (32 : ℚ) * (n : ℚ) ^ 2 + (376 / 3 : ℚ) * (n : ℚ) + (256 : ℚ) ∧
    layer n 2 1 = (5 : ℚ) * (n : ℚ) ^ 4 + (123 / 2 : ℚ) * (n : ℚ) ^ 3 + (497 / 2 : ℚ) * (n : ℚ) ^ 2 + (510 : ℚ) * (n : ℚ) ∧
    layer n 2 2 = (4 : ℚ) * (n : ℚ) ^ 5 + (155 / 3 : ℚ) * (n : ℚ) ^ 4 + (671 / 3 : ℚ) * (n : ℚ) ^ 3 + (1462 / 3 : ℚ) * (n : ℚ) ^ 2 + (358 / 3 : ℚ) * (n : ℚ) ∧
    layer n 2 3 = (3 / 2 : ℚ) * (n : ℚ) ^ 6 + (62 / 3 : ℚ) * (n : ℚ) ^ 5 + (1183 / 12 : ℚ) * (n : ℚ) ^ 4 + (239 : ℚ) * (n : ℚ) ^ 3 + (1859 / 12 : ℚ) * (n : ℚ) ^ 2 + (85 / 3 : ℚ) * (n : ℚ) := by
  obtain ⟨p0, p1, p2, p3⟩ := lay1_58 n
  obtain ⟨e0, e1, e2, e3⟩ := ext58 n
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [layS58 n 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
      Nat.sub_self, p0, p1, p2, p3, e0, e1, e2, e3]
    push_cast
    ring

theorem lay3_58 (n : ℕ) :
    layer n 3 0 = (32 / 3 : ℚ) * (n : ℚ) ^ 3 + (128 : ℚ) * (n : ℚ) ^ 2 + (1504 / 3 : ℚ) * (n : ℚ) + (1024 : ℚ) ∧
    layer n 3 1 = (23 : ℚ) * (n : ℚ) ^ 4 + (561 / 2 : ℚ) * (n : ℚ) ^ 3 + (2243 / 2 : ℚ) * (n : ℚ) ^ 2 + (2298 : ℚ) * (n : ℚ) ∧
    layer n 3 2 = (62 / 3 : ℚ) * (n : ℚ) ^ 5 + (261 : ℚ) * (n : ℚ) ^ 4 + (3305 / 3 : ℚ) * (n : ℚ) ^ 3 + (2376 : ℚ) * (n : ℚ) ^ 2 + (1484 / 3 : ℚ) * (n : ℚ) ∧
    layer n 3 3 = (76 / 9 : ℚ) * (n : ℚ) ^ 6 + (449 / 4 : ℚ) * (n : ℚ) ^ 5 + (18541 / 36 : ℚ) * (n : ℚ) ^ 4 + (14659 / 12 : ℚ) * (n : ℚ) ^ 3 + (25165 / 36 : ℚ) * (n : ℚ) ^ 2 + (341 / 3 : ℚ) * (n : ℚ) := by
  obtain ⟨p0, p1, p2, p3⟩ := lay2_58 n
  obtain ⟨e0, e1, e2, e3⟩ := ext58 n
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [layS58 n 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
      Nat.sub_self, p0, p1, p2, p3, e0, e1, e2, e3]
    push_cast
    ring

theorem lay4_58 (n : ℕ) :
    layer n 4 0 = (128 / 3 : ℚ) * (n : ℚ) ^ 3 + (512 : ℚ) * (n : ℚ) ^ 2 + (6016 / 3 : ℚ) * (n : ℚ) + (4096 : ℚ) ∧
    layer n 4 1 = (101 : ℚ) * (n : ℚ) ^ 4 + (2451 / 2 : ℚ) * (n : ℚ) ^ 3 + (9737 / 2 : ℚ) * (n : ℚ) ^ 2 + (9966 : ℚ) * (n : ℚ) ∧
    layer n 4 2 = (98 : ℚ) * (n : ℚ) ^ 5 + (3665 / 3 : ℚ) * (n : ℚ) ^ 4 + (15227 / 3 : ℚ) * (n : ℚ) ^ 3 + (32620 / 3 : ℚ) * (n : ℚ) ^ 2 + (6040 / 3 : ℚ) * (n : ℚ) ∧
    layer n 4 3 = (763 / 18 : ℚ) * (n : ℚ) ^ 6 + (1655 / 3 : ℚ) * (n : ℚ) ^ 5 + (88877 / 36 : ℚ) * (n : ℚ) ^ 4 + (17314 / 3 : ℚ) * (n : ℚ) ^ 3 + (108785 / 36 : ℚ) * (n : ℚ) ^ 2 + (455 : ℚ) * (n : ℚ) := by
  obtain ⟨p0, p1, p2, p3⟩ := lay3_58 n
  obtain ⟨e0, e1, e2, e3⟩ := ext58 n
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [layS58 n 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
      Nat.sub_self, p0, p1, p2, p3, e0, e1, e2, e3]
    push_cast
    ring

theorem lay5_58 (n : ℕ) :
    layer n 5 0 = (512 / 3 : ℚ) * (n : ℚ) ^ 3 + (2048 : ℚ) * (n : ℚ) ^ 2 + (24064 / 3 : ℚ) * (n : ℚ) + (16384 : ℚ) ∧
    layer n 5 1 = (431 : ℚ) * (n : ℚ) ^ 4 + (10425 / 2 : ℚ) * (n : ℚ) ^ 3 + (41243 / 2 : ℚ) * (n : ℚ) ^ 2 + (42186 : ℚ) * (n : ℚ) ∧
    layer n 5 2 = (1322 / 3 : ℚ) * (n : ℚ) ^ 5 + (5449 : ℚ) * (n : ℚ) ^ 4 + (67217 / 3 : ℚ) * (n : ℚ) ^ 3 + (47780 : ℚ) * (n : ℚ) ^ 2 + (24368 / 3 : ℚ) * (n : ℚ) ∧
    layer n 5 3 = (198 : ℚ) * (n : ℚ) ^ 6 + (10173 / 4 : ℚ) * (n : ℚ) ^ 5 + (134351 / 12 : ℚ) * (n : ℚ) ^ 4 + (311015 / 12 : ℚ) * (n : ℚ) ^ 3 + (152815 / 12 : ℚ) * (n : ℚ) ^ 2 + (5461 / 3 : ℚ) * (n : ℚ) := by
  obtain ⟨p0, p1, p2, p3⟩ := lay4_58 n
  obtain ⟨e0, e1, e2, e3⟩ := ext58 n
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [layS58 n 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
      Nat.sub_self, p0, p1, p2, p3, e0, e1, e2, e3]
    push_cast
    ring

/-- Hardin's sextic. -/
def Q58 (n : ℚ) : ℚ :=
  198 * n ^ 6 + 35807 / 12 * n ^ 5 + 204911 / 12 * n ^ 4 + 214827 / 4 * n ^ 3 +
    998209 / 12 * n ^ 2 + 180451 / 3 * n + 16384

theorem a_Q58 (n : ℕ) : a n = Q58 n := by
  obtain ⟨p0, p1, p2, p3⟩ := lay5_58 n
  unfold a
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2, p3]
  unfold Q58
  ring

theorem rec58 (n : ℕ) (hn : 7 < n) :
    a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
      21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
    show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
    show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
    show m + 8 - 7 = m + 1 by omega]
  simp only [a_Q58, Q58]
  push_cast
  ring

open PowerSeries in
theorem gf_generic58 (f : ℕ → ℚ) (hf0 : f 0 = 0) (hf : ∀ n, f (n + 1) = Q58 ((n : ℚ) + 1)) :
    PowerSeries.mk f * (1 - X) ^ 7 =
      X * (233683 - 355334 * X + 592371 * X ^ 2 - 563481 * X ^ 3 + 333624 * X ^ 4 -
        114687 * X ^ 5 + 16384 * X ^ 6) := by
  have key : PowerSeries.mk f * (1 - X) ^ 7 =
      C 1 * (PowerSeries.mk f * X ^ 0) - C 7 * (PowerSeries.mk f * X ^ 1) +
        C 21 * (PowerSeries.mk f * X ^ 2) - C 35 * (PowerSeries.mk f * X ^ 3) +
        C 35 * (PowerSeries.mk f * X ^ 4) - C 21 * (PowerSeries.mk f * X ^ 5) +
        C 7 * (PowerSeries.mk f * X ^ 6) - C 1 * (PowerSeries.mk f * X ^ 7) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) * (233683 - 355334 * X + 592371 * X ^ 2 - 563481 * X ^ 3 +
      333624 * X ^ 4 - 114687 * X ^ 5 + 16384 * X ^ 6) =
      C 233683 * X ^ 1 - C 355334 * X ^ 2 + C 592371 * X ^ 3 - C 563481 * X ^ 4 +
        C 333624 * X ^ 5 - C 114687 * X ^ 6 + C 16384 * X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 8
  · interval_cases k <;> simp [hf0, hf, Q58] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    simp only [show 0 ≤ j + 8 by omega, show 1 ≤ j + 8 by omega, show 2 ≤ j + 8 by omega,
      show 3 ≤ j + 8 by omega, show 4 ≤ j + 8 by omega, show 5 ≤ j + 8 by omega,
      show 6 ≤ j + 8 by omega, show 7 ≤ j + 8 by omega,
      show j + 8 - 0 = (j + 7) + 1 by omega, show j + 8 - 1 = (j + 6) + 1 by omega,
      show j + 8 - 2 = (j + 5) + 1 by omega, show j + 8 - 3 = (j + 4) + 1 by omega,
      show j + 8 - 4 = (j + 3) + 1 by omega, show j + 8 - 5 = (j + 2) + 1 by omega,
      show j + 8 - 6 = (j + 1) + 1 by omega, show j + 8 - 7 = j + 1 by omega,
      show ¬ (j + 8 = 1) by omega, show ¬ (j + 8 = 2) by omega, show ¬ (j + 8 = 3) by omega,
      show ¬ (j + 8 = 4) by omega, show ¬ (j + 8 = 5) by omega, show ¬ (j + 8 = 6) by omega,
      show ¬ (j + 8 = 7) by omega, if_true, if_false, hf]
    simp only [Q58]
    push_cast
    ring

open PowerSeries in
theorem gen_fun58 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * (1 - X) ^ 7 =
      X * (233683 - 355334 * X + 592371 * X ^ 2 - 563481 * X ^ 3 + 333624 * X ^ 4 -
        114687 * X ^ 5 + 16384 * X ^ 6) := by
  refine gf_generic58 _ (by simp) fun n => ?_
  simp only [Nat.succ_ne_zero, if_false]
  rw [a_Q58]
  push_cast
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250858.main := by
  refine ⟨fun n _ => ?_, fun n hn => OMA.Helpers.rec58 n hn, ?_⟩
  · rw [OMA.Helpers.a_Q58]
    rfl
  · intro X
    exact OMA.Helpers.gen_fun58
-- Re-run after the statement or reduction merged upstream.
