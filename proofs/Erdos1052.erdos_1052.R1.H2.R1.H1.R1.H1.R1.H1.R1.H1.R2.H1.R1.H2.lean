import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H2

Hypothesis H2 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1`:
no unitary perfect number `n = 2 ^ m * 3 ^ 5 * (simple odd primes)` with `262 ≤ m` has
`m % 4 = 2`, `m % 8 = 4`, or `m % 16 = 8`.
-/

namespace OMA.P_Erdos1052_z3_e5_loweven

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

-- Section 1. The checks, as computable functions on lists of numbers.

inductive FacTree where
  | leaf
  | node (k f : ℕ) (l r : FacTree)

def hasFac (v : ℕ) : FacTree → Bool
  | .leaf => false
  | .node k f l r =>
    if Nat.beq v k then Nat.blt 1 f && Nat.blt f v && Nat.beq (Nat.mod v f) 0
    else if Nat.blt v k then hasFac v l
    else hasFac v r

def smallDiv (v : ℕ) : List ℕ → Bool
  | [] => false
  | q :: t =>
    if Nat.beq (Nat.mod v q) 0 then
      if Nat.blt q v then true else smallDiv v t
    else smallDiv v t

def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

def comp (T : FacTree) (v : ℕ) : Bool :=
  if smallDiv v smallPrimes then true else hasFac v T

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => if Nat.beq v x then true else memB v t

def dead (T : FacTree) (X Y : List ℕ) (v : ℕ) : Bool :=
  if Nat.beq v 0 then true
  else if memB v X then true
  else if memB v Y then true
  else comp T v

def notDivAny (c : ℕ) : List ℕ → Bool
  | [] => true
  | x :: t => if Nat.beq (Nat.mod (Nat.add x 1) c) 0 then false else notDivAny c t

def filterNotDiv (y1 : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: t => if Nat.beq (Nat.mod y1 c) 0 then filterNotDiv y1 t else c :: filterNotDiv y1 t

def opensAux (c2 : ℕ) (X : List ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: t =>
    if Nat.beq c 61 then opensAux c2 X t
    else if Nat.beq c c2 then opensAux c2 X t
    else if notDivAny c X then c :: opensAux c2 X t
    else opensAux c2 X t

def opens (c2 : ℕ) (X : List ℕ) : List ℕ := opensAux c2 X X

def opensCons (c2 y : ℕ) (X O : List ℕ) : List ℕ :=
  let rest := filterNotDiv (Nat.add y 1) O
  if Nat.beq y 61 then rest
  else if Nat.beq y c2 then rest
  else if notDivAny y (y :: X) then y :: rest
  else rest

def succProd : List ℕ → ℕ
  | [] => 1
  | x :: t => Nat.mul (Nat.add x 1) (succProd t)

def listProd : List ℕ → ℕ
  | [] => 1
  | x :: t => Nat.mul x (listProd t)

def listLen : List ℕ → ℕ
  | [] => 0
  | _ :: t => Nat.add 1 (listLen t)

def addProd (N c : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: t =>
    let cd := Nat.mul c d
    if Nat.ble cd N then d :: cd :: addProd N c t else d :: addProd N c t

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => addProd N c (subProdsLe N t)

def candsForD (N N2 p3 : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | d :: t, acc =>
    let w := Nat.mul p3 d
    let q := Nat.div N w
    let v := Nat.sub (Nat.mul (Nat.pow 2 (Nat.add (Nat.log2 q) 1)) w) 1
    if Nat.blt (Nat.add v 1) N2 then candsForD N N2 p3 t (v :: acc)
    else candsForD N N2 p3 t acc

def candsJ (O : List ℕ) (sMod N N2 : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, p3, acc =>
    if Nat.blt N p3 then acc
    else if Nat.beq (Nat.mod (Nat.mul p3 sMod) 729) 0 then acc
    else
      let acc' := candsForD N N2 p3 (subProdsLe (Nat.div N p3) O) acc
      candsJ O sMod N N2 k (Nat.mul p3 3) acc'

def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  candsJ O (Nat.mod S 729) N (Nat.mul 2 N) 6 1 []

def cands (c2 : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens c2 X) (succProd X) N

def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (if Nat.ble v u then v else u)

def removeEq (v : ℕ) : List ℕ → List ℕ
  | [] => []
  | u :: t => if Nat.beq u v then removeEq v t else u :: removeEq v t

def firstLive (T : FacTree) (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v =>
      let r := removeEq v l
      if dead T X Y v then firstLive T X Y f r
      else some (v, r)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 243 Pi) (Nat.mul 122 S)

def ledgerLeftMod (s : ℕ) : ℕ :=
  if Nat.beq (Nat.mod (Nat.mul 3 s) 729) 0 then 0
  else if Nat.beq (Nat.mod (Nat.mul 9 s) 729) 0 then 1
  else if Nat.beq (Nat.mod (Nat.mul 27 s) 729) 0 then 2
  else if Nat.beq (Nat.mod (Nat.mul 81 s) 729) 0 then 3
  else if Nat.beq (Nat.mod (Nat.mul 243 s) 729) 0 then 4
  else 5

def lowOkE (E S Pi N : ℕ) : Bool :=
  if Nat.ble 5 N then
    Nat.blt
      (Nat.mul (Nat.mul 2250502776992565297274 S) (Nat.pow (Nat.add N 1) (Nat.add E 1)))
      (Nat.mul (Nat.mul (Nat.mul 4482558809911421042688 Pi) (Nat.pow (Nat.sub N 1) E)) (Nat.sub N 3))
  else false

def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  lowOkE (Nat.add (listLen O) (ledgerLeftMod (Nat.mod S 729))) S Pi N

def listEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: t1, b :: t2 => if Nat.beq a b then listEq t1 t2 else false
  | _, _ => false

def inHoles (X Y : List ℕ) (N : ℕ) : List (List ℕ × List ℕ × ℕ) → Bool
  | [] => false
  | (hx, hy, hn) :: t =>
    if Nat.beq hn N then
      if listEq hx X then
        if listEq hy Y then true else inHoles X Y N t
      else inHoles X Y N t
    else inHoles X Y N t

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m c2 : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  h61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  hc2 : ∀ p ∈ P, ¬ c2 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem not_hasFac {p : ℕ} (hp : p.Prime) : ∀ T : FacTree, hasFac p T = false
  | .leaf => rfl
  | .node k f l r => by
    unfold hasFac
    split_ifs with h1 h2
    · by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hc
      obtain ⟨⟨h1f, hfp⟩, hmod⟩ := hc
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)) with h | h <;> omega
    · exact not_hasFac hp l
    · exact not_hasFac hp r

theorem not_smallDiv {p : ℕ} (hp : p.Prime) : ∀ l : List ℕ, (∀ q ∈ l, 1 < q) → smallDiv p l = false
  | [], _ => rfl
  | q :: t, hl => by
    unfold smallDiv
    split_ifs with hmod hlt
    · have hq1 : 1 < q := hl q List.mem_cons_self
      have hqlt : q < p := Nat.blt_eq.mp hlt
      have hqd : q ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
      rcases (Nat.dvd_prime hp).mp hqd with h | h <;> omega
    · exact not_smallDiv hp t (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    · exact not_smallDiv hp t (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem not_comp (T : FacTree) {p : ℕ} (hp : p.Prime) : comp T p = false := by
  have hsm : ∀ q ∈ smallPrimes, 1 < q := by decide
  unfold comp
  rw [not_smallDiv hp smallPrimes hsm]
  exact not_hasFac hp T

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    split_ifs with h
    · have hvx : v = x := Nat.eq_of_beq_eq_true h
      subst hvx
      simp
    · rw [memB_iff v t, List.mem_cons]
      have hne : v ≠ x := fun e => h (e ▸ Nat.beq_refl v)
      simp [hne]

theorem dead_false_iff (T : FacTree) (X Y : List ℕ) (v : ℕ) :
    dead T X Y v = false ↔ v ≠ 0 ∧ v ∉ X ∧ v ∉ Y ∧ comp T v = false := by
  unfold dead
  split_ifs with h0 hX hY
  · simp [Nat.eq_of_beq_eq_true h0]
  · simp [(memB_iff v X).mp hX]
  · simp [(memB_iff v Y).mp hY]
  · have hv0 : v ≠ 0 := fun e => h0 (e ▸ Nat.beq_refl 0)
    have hvX : v ∉ X := fun hm => hX ((memB_iff v X).mpr hm)
    have hvY : v ∉ Y := fun hm => hY ((memB_iff v Y).mpr hm)
    simp [hv0, hvX, hvY]

theorem dead_cons {T : FacTree} {X Y : List ℕ} {y v : ℕ} (h : dead T X (y :: Y) v = false) :
    dead T X Y v = false ∧ v ≠ y := by
  rw [dead_false_iff] at h ⊢
  obtain ⟨h0, hX, hY, hc⟩ := h
  refine ⟨⟨h0, hX, fun hm => hY (List.mem_cons_of_mem _ hm), hc⟩,
    fun e => hY (e ▸ List.mem_cons_self)⟩

theorem notDivAny_iff (c : ℕ) : ∀ X : List ℕ, notDivAny c X = true ↔ ∀ x ∈ X, ¬ c ∣ x + 1
  | [] => by simp [notDivAny]
  | x :: t => by
    unfold notDivAny
    split_ifs with h
    · have hd : c ∣ x + 1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
      exact ⟨fun hf => absurd hf (by decide), fun hall => absurd hd (hall x List.mem_cons_self)⟩
    · have hnd : ¬ c ∣ x + 1 := fun hd => h (by
        have h0 : Nat.mod (Nat.add x 1) c = 0 := Nat.mod_eq_zero_of_dvd hd
        rw [h0]
        exact Nat.beq_refl 0)
      rw [notDivAny_iff c t]
      constructor
      · intro hall y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hnd
        · exact hall y hy
      · intro hall y hy
        exact hall y (List.mem_cons_of_mem _ hy)

theorem mem_opensAux (c2 : ℕ) (X : List ℕ) : ∀ (L : List ℕ) (c : ℕ),
    c ∈ opensAux c2 X L ↔ c ∈ L ∧ c ≠ 61 ∧ c ≠ c2 ∧ ∀ x ∈ X, ¬ c ∣ x + 1
  | [], c => by simp [opensAux]
  | a :: t, c => by
    unfold opensAux
    split_ifs with h61 hc2 hnd
    · have ha : a = 61 := Nat.eq_of_beq_eq_true h61
      rw [mem_opensAux c2 X t c, List.mem_cons]
      constructor
      · rintro ⟨ht, h1, h2, h3⟩; exact ⟨Or.inr ht, h1, h2, h3⟩
      · rintro ⟨rfl | ht, h1, h2, h3⟩
        · exact absurd ha h1
        · exact ⟨ht, h1, h2, h3⟩
    · have ha : a = c2 := Nat.eq_of_beq_eq_true hc2
      rw [mem_opensAux c2 X t c, List.mem_cons]
      constructor
      · rintro ⟨ht, h1, h2, h3⟩; exact ⟨Or.inr ht, h1, h2, h3⟩
      · rintro ⟨rfl | ht, h1, h2, h3⟩
        · exact absurd ha h2
        · exact ⟨ht, h1, h2, h3⟩
    · have ha61 : a ≠ 61 := fun e => h61 (e ▸ Nat.beq_refl 61)
      have hac2 : a ≠ c2 := fun e => hc2 (e ▸ Nat.beq_refl c2)
      have hand := (notDivAny_iff a X).mp hnd
      rw [List.mem_cons, mem_opensAux c2 X t c, List.mem_cons]
      constructor
      · rintro (rfl | ⟨ht, h1, h2, h3⟩)
        · exact ⟨Or.inl rfl, ha61, hac2, hand⟩
        · exact ⟨Or.inr ht, h1, h2, h3⟩
      · rintro ⟨rfl | ht, h1, h2, h3⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, h1, h2, h3⟩
    · rw [mem_opensAux c2 X t c, List.mem_cons]
      constructor
      · rintro ⟨ht, h1, h2, h3⟩; exact ⟨Or.inr ht, h1, h2, h3⟩
      · rintro ⟨rfl | ht, h1, h2, h3⟩
        · exact absurd ((notDivAny_iff c X).mpr h3) hnd
        · exact ⟨ht, h1, h2, h3⟩

theorem mem_opens {c2 : ℕ} {X : List ℕ} {c : ℕ} :
    c ∈ opens c2 X ↔ c ∈ X ∧ c ≠ 61 ∧ c ≠ c2 ∧ ∀ x ∈ X, ¬ c ∣ x + 1 :=
  mem_opensAux c2 X X c

theorem opensAux_cons (c2 y : ℕ) (X : List ℕ) : ∀ L : List ℕ,
    opensAux c2 (y :: X) L = filterNotDiv (Nat.add y 1) (opensAux c2 X L)
  | [] => rfl
  | c :: t => by
    unfold opensAux
    by_cases h61 : Nat.beq c 61 = true
    · rw [if_pos h61, if_pos h61]
      exact opensAux_cons c2 y X t
    · rw [if_neg h61, if_neg h61]
      by_cases hc2 : Nat.beq c c2 = true
      · rw [if_pos hc2, if_pos hc2]
        exact opensAux_cons c2 y X t
      · rw [if_neg hc2, if_neg hc2]
        conv_lhs => unfold notDivAny
        cases hmod : Nat.beq (Nat.mod (Nat.add y 1) c) 0 <;>
        cases hnd : notDivAny c X <;>
        simp [filterNotDiv, hmod, opensAux_cons c2 y X t]

theorem opens_cons (c2 y : ℕ) (X : List ℕ) : opens c2 (y :: X) = opensCons c2 y X (opens c2 X) := by
  unfold opens opensCons
  conv_lhs => unfold opensAux
  rw [opensAux_cons c2 y X X]

theorem succProd_eq_map : ∀ X : List ℕ, succProd X = (X.map (fun x => x + 1)).prod
  | [] => rfl
  | x :: t => by
    unfold succProd
    rw [List.map_cons, List.prod_cons, succProd_eq_map t]
    rfl

theorem listProd_eq_prod : ∀ X : List ℕ, listProd X = X.prod
  | [] => rfl
  | x :: t => by
    unfold listProd
    rw [List.prod_cons, listProd_eq_prod t]
    rfl

theorem listLen_eq_length : ∀ X : List ℕ, listLen X = X.length
  | [] => rfl
  | _ :: t => by
    change 1 + listLen t = t.length + 1
    rw [listLen_eq_length t]
    omega

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X := by
  rw [succProd_eq_map]
  exact List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = listProd X := by
  rw [listProd_eq_prod, List.prod_toFinset _ hn, List.map_id']

theorem mem_addProd {N c d : ℕ} : ∀ {l : List ℕ}, d ∈ l → d ∈ addProd N c l
  | [], h => absurd h List.not_mem_nil
  | a :: t, h => by
    unfold addProd
    dsimp only
    rcases List.mem_cons.mp h with rfl | ht
    · split_ifs <;> exact List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_addProd ht))
      · exact List.mem_cons_of_mem _ (mem_addProd ht)

theorem mem_addProd_mul {N c d : ℕ} : ∀ {l : List ℕ}, d ∈ l → c * d ≤ N → c * d ∈ addProd N c l
  | [], h, _ => absurd h List.not_mem_nil
  | a :: t, h, hle => by
    unfold addProd
    dsimp only
    rcases List.mem_cons.mp h with rfl | ht
    · have hble : Nat.ble (Nat.mul c d) N = true := Nat.ble_eq.mpr hle
      rw [if_pos hble]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_addProd_mul ht hle))
      · exact List.mem_cons_of_mem _ (mem_addProd_mul ht hle)

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact mem_addProd_mul (mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N) hdN
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact mem_addProd (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem lt_of_mem_candsForD {N N2 p3 : ℕ} : ∀ (ds acc : List ℕ),
    (∀ v ∈ acc, v + 1 < N2) → ∀ v ∈ candsForD N N2 p3 ds acc, v + 1 < N2
  | [], acc, hacc, v, hv => hacc v hv
  | d :: t, acc, hacc, v, hv => by
    unfold candsForD at hv
    dsimp only at hv
    split_ifs at hv with hlt
    · refine lt_of_mem_candsForD t _ (fun u hu => ?_) v hv
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Nat.blt_eq.mp hlt
      · exact hacc u hu
    · exact lt_of_mem_candsForD t acc hacc v hv

theorem lt_of_mem_candsJ {O : List ℕ} {sMod N N2 : ℕ} : ∀ (k p3 : ℕ) (acc : List ℕ),
    (∀ v ∈ acc, v + 1 < N2) → ∀ v ∈ candsJ O sMod N N2 k p3 acc, v + 1 < N2
  | 0, _, acc, hacc, v, hv => hacc v hv
  | k + 1, p3, acc, hacc, v, hv => by
    unfold candsJ at hv
    split_ifs at hv with h1 h2
    · exact hacc v hv
    · exact hacc v hv
    · exact lt_of_mem_candsJ k (Nat.mul p3 3) _ (lt_of_mem_candsForD _ acc hacc) v hv

theorem lt_of_mem_cands {c2 : ℕ} {X : List ℕ} {N v : ℕ} (hv : v ∈ cands c2 X N) : v + 1 < 2 * N :=
  lt_of_mem_candsJ 6 1 [] (fun _ h => absurd h List.not_mem_nil) v hv

theorem mem_candsForD_acc {N N2 p3 : ℕ} : ∀ (ds acc : List ℕ) {v : ℕ},
    v ∈ acc → v ∈ candsForD N N2 p3 ds acc
  | [], _, _, hv => hv
  | _ :: t, acc, _, hv => by
    unfold candsForD
    dsimp only
    split_ifs
    · exact mem_candsForD_acc t _ (List.mem_cons_of_mem _ hv)
    · exact mem_candsForD_acc t acc hv

theorem mem_candsForD {N N2 p3 : ℕ} : ∀ (ds acc : List ℕ) {d : ℕ}, d ∈ ds →
    2 ^ (Nat.log2 (N / (p3 * d)) + 1) * (p3 * d) - 1 + 1 < N2 →
    2 ^ (Nat.log2 (N / (p3 * d)) + 1) * (p3 * d) - 1 ∈ candsForD N N2 p3 ds acc
  | [], _, _, hd, _ => absurd hd List.not_mem_nil
  | a :: t, acc, d, hd, hlt => by
    unfold candsForD
    dsimp only
    rcases List.mem_cons.mp hd with rfl | ht
    · have hblt : Nat.blt (Nat.add (Nat.sub (Nat.mul (Nat.pow 2 (Nat.add (Nat.log2 (Nat.div N (Nat.mul p3 d))) 1))
          (Nat.mul p3 d)) 1) 1) N2 = true := Nat.blt_eq.mpr hlt
      rw [if_pos hblt]
      exact mem_candsForD_acc t _ List.mem_cons_self
    · split_ifs
      · exact mem_candsForD t _ ht hlt
      · exact mem_candsForD t acc ht hlt

theorem mem_candsJ_acc {O : List ℕ} {sMod N N2 : ℕ} : ∀ (k p3 : ℕ) (acc : List ℕ) {v : ℕ},
    v ∈ acc → v ∈ candsJ O sMod N N2 k p3 acc
  | 0, _, _, _, hv => hv
  | k + 1, p3, acc, _, hv => by
    unfold candsJ
    split_ifs
    · exact hv
    · exact hv
    · exact mem_candsJ_acc k (Nat.mul p3 3) _ (mem_candsForD_acc _ acc hv)

theorem mem_candsJ_gen {O : List ℕ} {S N N2 : ℕ} : ∀ (k r p3 : ℕ) (acc : List ℕ) {d : ℕ},
    r < k → p3 * 3 ^ r ≤ N → ¬ 729 ∣ p3 * 3 ^ r * S →
    d ∈ subProdsLe (N / (p3 * 3 ^ r)) O →
    2 ^ (Nat.log2 (N / (p3 * 3 ^ r * d)) + 1) * (p3 * 3 ^ r * d) - 1 + 1 < N2 →
    2 ^ (Nat.log2 (N / (p3 * 3 ^ r * d)) + 1) * (p3 * 3 ^ r * d) - 1 ∈ candsJ O (S % 729) N N2 k p3 acc
  | 0, _, _, _, _, hr, _, _, _, _ => absurd hr (Nat.not_lt_zero _)
  | k + 1, r, p3, acc, d, hr, hle, hnd, hd, hlt => by
    have hp3N : p3 ≤ N := (Nat.le_mul_of_pos_right p3 (by positivity : 0 < 3 ^ r)).trans hle
    have hblt : Nat.blt N p3 = false := by
      by_contra hc
      rw [Bool.not_eq_false, Nat.blt_eq] at hc
      omega
    have hbeq : Nat.beq (Nat.mod (Nat.mul p3 (S % 729)) 729) 0 = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      have h0 : p3 * (S % 729) % 729 = 0 := Nat.eq_of_beq_eq_true hc
      have h1 : p3 * S % 729 = 0 := by
        rw [Nat.mul_mod, ← Nat.mod_mod S 729, ← Nat.mul_mod]
        exact h0
      have hd1 : 729 ∣ p3 * S := Nat.dvd_of_mod_eq_zero h1
      have hd2 : 729 ∣ p3 * 3 ^ r * S := by
        have e : p3 * 3 ^ r * S = (p3 * S) * 3 ^ r := by ring
        rw [e]
        exact hd1.mul_right _
      exact hnd hd2
    unfold candsJ
    rw [if_neg (fun h => by rw [hblt] at h; exact Bool.false_ne_true h),
      if_neg (fun h => by rw [hbeq] at h; exact Bool.false_ne_true h)]
    rcases r with _ | r'
    · simp only [pow_zero, mul_one] at hd hlt ⊢
      exact mem_candsJ_acc k (Nat.mul p3 3) _ (mem_candsForD _ acc hd hlt)
    · have e : p3 * 3 ^ (r' + 1) = Nat.mul p3 3 * 3 ^ r' := by
        change p3 * 3 ^ (r' + 1) = p3 * 3 * 3 ^ r'
        ring
      rw [e] at hle hnd hd hlt ⊢
      exact mem_candsJ_gen k r' (Nat.mul p3 3) _ (by omega) hle hnd hd hlt

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      split_ifs with hvu
      · have hle : v ≤ u := Nat.ble_eq.mp hvu
        refine ⟨List.mem_cons_self, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact le_refl _
        · exact hle.trans (hmin w hw)
      · have hgt : u ≤ v := by
          by_contra hlt
          exact hvu (Nat.ble_eq.mpr (by omega))
        refine ⟨List.mem_cons_of_mem _ hut, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hgt
        · exact hmin w hw

theorem mem_removeEq {v : ℕ} : ∀ (l : List ℕ) (u : ℕ), u ∈ removeEq v l ↔ u ∈ l ∧ u ≠ v
  | [], u => by simp [removeEq]
  | a :: t, u => by
    unfold removeEq
    split_ifs with h
    · have ha : a = v := Nat.eq_of_beq_eq_true h
      rw [mem_removeEq t u, List.mem_cons]
      constructor
      · rintro ⟨ht, hne⟩; exact ⟨Or.inr ht, hne⟩
      · rintro ⟨rfl | ht, hne⟩
        · exact absurd ha hne
        · exact ⟨ht, hne⟩
    · have hne : a ≠ v := fun e => h (e ▸ Nat.beq_refl v)
      rw [List.mem_cons, mem_removeEq t u, List.mem_cons]
      constructor
      · rintro (rfl | ⟨ht, hne'⟩)
        · exact ⟨Or.inl rfl, hne⟩
        · exact ⟨Or.inr ht, hne'⟩
      · rintro ⟨rfl | ht, hne'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, hne'⟩

theorem length_removeEq_le (v : ℕ) : ∀ l : List ℕ, (removeEq v l).length ≤ l.length
  | [] => le_refl 0
  | a :: t => by
    unfold removeEq
    have ih := length_removeEq_le v t
    split_ifs
    · rw [List.length_cons]; omega
    · rw [List.length_cons, List.length_cons]; omega

theorem length_removeEq_lt {v : ℕ} : ∀ l : List ℕ, v ∈ l → (removeEq v l).length < l.length
  | [], hv => absurd hv List.not_mem_nil
  | a :: t, hv => by
    unfold removeEq
    split_ifs with h
    · have := length_removeEq_le v t
      rw [List.length_cons]; omega
    · have hne : a ≠ v := fun e => h (e ▸ Nat.beq_refl v)
      rcases List.mem_cons.mp hv with rfl | ht
      · exact absurd rfl hne
      · have ih := length_removeEq_lt t ht
        rw [List.length_cons, List.length_cons]; omega

theorem firstLive_some (T : FacTree) (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive T X Y f l = some (y, r) →
    y ∈ l ∧ dead T X Y y = false ∧ (∀ v ∈ l, dead T X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead T X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some T X Y f _ y r h
        have hne : ∀ w ∈ l, dead T X Y w = false → w ≠ v := fun w _ hwd he => by
          rw [he, hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨((mem_removeEq l y).mp hy).1, hyd,
          fun w hw hwd => hymin w ((mem_removeEq l w).mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w ((mem_removeEq l w).mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => ((mem_removeEq l w).mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => (mem_removeEq l w).mpr ⟨hw, hwy⟩,
          fun w hw => ((mem_removeEq l w).mp hw).1⟩

theorem firstLive_none (T : FacTree) (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ),
    l.length < f → firstLive T X Y f l = none → ∀ v ∈ l, dead T X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen := length_removeEq_lt l hvl
        have ih := firstLive_none T X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w ((mem_removeEq l w).mpr ⟨hw, hwv⟩)

theorem listEq_eq_true : ∀ (l1 l2 : List ℕ), listEq l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listEq] at h
  | _ :: _, [], h => by simp [listEq] at h
  | a :: t1, b :: t2, h => by
    unfold listEq at h
    split_ifs at h with hab
    · rw [Nat.eq_of_beq_eq_true hab, listEq_eq_true t1 t2 h]

theorem inHoles_eq_true {X Y : List ℕ} {N : ℕ} : ∀ holes : List (List ℕ × List ℕ × ℕ),
    inHoles X Y N holes = true → (X, Y, N) ∈ holes
  | [], h => by simp [inHoles] at h
  | (hx, hy, hn) :: t, h => by
    unfold inHoles at h
    split_ifs at h with h1 h2 h3
    · have e1 := Nat.eq_of_beq_eq_true h1
      have e2 := listEq_eq_true hx X h2
      have e3 := listEq_eq_true hy Y h3
      subst e1 e2 e3
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (inHoles_eq_true t h)
    · exact List.mem_cons_of_mem _ (inHoles_eq_true t h)
    · exact List.mem_cons_of_mem _ (inHoles_eq_true t h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem dvd_729_of_mod_eq_zero {k S : ℕ}
    (h : Nat.beq (Nat.mod (Nat.mul k (Nat.mod S 729)) 729) 0 = true) : 3 ^ 6 ∣ k * S := by
  have h0 : k * (S % 729) % 729 = 0 := Nat.eq_of_beq_eq_true h
  have h1 : k * S % 729 = 0 := by
    rw [Nat.mul_mod, ← Nat.mod_mod S 729, ← Nat.mul_mod]
    exact h0
  exact (show (3 ^ 6 : ℕ) = 729 by decide) ▸ Nat.dvd_of_mod_eq_zero h1

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem (T : FacTree) {m c2 : ℕ} {P : Finset ℕ} (C : Ctx P m c2) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands c2 X N ∧ dead T X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens c2 X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens.mpr ⟨hcX, fun e => C.h61 p hp (e ▸ hcp), fun e => C.hc2 p hp (e ▸ hcp),
      fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens c2 X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens c2 X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (mem_opens.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 729 ∣ 1 * 3 ^ j * succProd X := fun h2 => by
    rw [one_mul] at h2
    have h2' : 3 ^ 6 ∣ 3 ^ j * succProd X := (show (3 ^ 6 : ℕ) = 729 by decide) ▸ h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2'.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    have h3jN : 1 * 3 ^ j ≤ N := by
      rw [one_mul]
      have hdpos : 0 < d := by
        by_contra hd0
        have : d = 0 := by omega
        rw [this, mul_zero] at hw0
        omega
      exact (Nat.le_mul_of_pos_right _ hdpos).trans hwN
    have hm' := mem_candsJ_gen (O := opens c2 X) (S := succProd X) (N := N) (N2 := 2 * N)
      6 j 1 [] (d := d) hjL h3jN hled (by simpa using hmem) (by simpa [hv] using hpN')
    rw [one_mul, hv] at hm'
    exact hm'
  · exact (dead_false_iff T X Y p).mpr ⟨hpp.ne_zero, hpX, fun hm => hY p hm hp, not_comp T hpp⟩

theorem extend (T : FacTree) {m c2 : ℕ} {P : Finset ℕ} (C : Ctx P m c2) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands c2 X N, dead T X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem T C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m c2 : ℕ} {P : Finset ℕ} (C : Ctx P m c2) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOkA (listProd X) (succProd X) = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOkA, Nat.ble_eq] at hchk
  have hchk2 : 2 * 243 * listProd X ≤ 244 * succProd X := by
    change 243 * listProd X ≤ 122 * succProd X at hchk
    omega
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    rw [succProd_eq_map]
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * listProd X) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * listProd X)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * listProd X)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk2)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m c2 : ℕ} {P : Finset ℕ} (C : Ctx P m c2) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (listProd X : ℚ)
  | [], _ => by simp [succProd, listProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (listProd t : ℚ) := by
      rw [listProd_eq_prod]
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd listProd
    rw [List.map_cons, List.prod_cons, ih]
    change (1 + 1 / (x : ℚ)) * ((succProd t : ℚ) / (listProd t : ℚ)) =
      (((x + 1) * succProd t : ℕ) : ℚ) / ((x * listProd t : ℕ) : ℚ)
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : 2250502776992565297274 * S * (N + 1) ^ (E + 1) <
      4482558809911421042688 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  have hc1 : (2 ^ 64 + 1) * 244 = 2 * 2250502776992565297274 := by norm_num
  have hc2 : 2 * 2 ^ 64 * 243 = 2 * 4482558809911421042688 := by norm_num
  have h2 : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ (E + 1) <
      2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (N - 3) := by
    rw [hc1, hc2]
    have hmul := Nat.mul_lt_mul_of_pos_left h (by norm_num : 0 < 2)
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h2
  have hq := (Nat.cast_lt (α := ℚ)).mpr h2
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m c2 : ℕ} {P : Finset ℕ} (C : Ctx P m c2) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOkA (opens c2 X) (succProd X) (listProd X) N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  unfold lowOkA lowOkE at hchk
  split_ifs at hchk with hN5b
  have hN5 : 5 ≤ N := Nat.ble_eq.mp hN5b
  have hnum : 2250502776992565297274 * succProd X *
      (N + 1) ^ ((opens c2 X).length + ledgerLeftMod (succProd X % 729) + 1) <
      4482558809911421042688 * listProd X *
        (N - 1) ^ ((opens c2 X).length + ledgerLeftMod (succProd X % 729)) * (N - 3) := by
    rw [← listLen_eq_length]
    exact Nat.blt_eq.mp hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens c2 X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens.mpr ⟨hcX, fun e => C.h61 q hqP (e ▸ (hg q).1), fun e => C.hc2 q hqP (e ▸ (hg q).1),
      fun x hx hcx => ?_⟩
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens c2 X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens c2 X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      ledgerLeftMod (succProd X % 729) := by
    unfold ledgerLeftMod
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega : 1 ≤ _) (by simpa using dvd_729_of_mod_eq_zero h1)
    · exact pow_mul_dvd (by omega : 2 ≤ _) (by simpa using dvd_729_of_mod_eq_zero h2)
    · exact pow_mul_dvd (by omega : 3 ≤ _) (by simpa using dvd_729_of_mod_eq_zero h3)
    · exact pow_mul_dvd (by omega : 4 ≤ _) (by simpa using dvd_729_of_mod_eq_zero h4)
    · exact pow_mul_dvd (by omega : 5 ≤ _) (by simpa using dvd_729_of_mod_eq_zero h5)
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens c2 X).length + ledgerLeftMod (succProd X % 729)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens c2 X).length + ledgerLeftMod (succProd X % 729)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < listProd X := by
    rw [listProd_eq_prod]
    exact List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (listProd X : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (listProd X : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (listProd X : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens c2 X).length + ledgerLeftMod (succProd X % 729)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (listProd X : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (listProd X : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens c2 X).length + ledgerLeftMod (succProd X % 729)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (listProd X : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (listProd X : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens c2 X).length + ledgerLeftMod (succProd X % 729)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

def search (T : FacTree) (c2 : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    if upOkA Pi S then true
    else if lowOkA O S Pi N then true
    else if inHoles X Y N holes then true
    else match firstLive T X Y (Nat.add (listLen l) 1) l with
      | none =>
        let N' := Nat.sub (Nat.mul 2 N) 1
        search T c2 holes f X Y N' O S Pi (candsA O S N')
      | some (y, r) =>
        let O' := opensCons c2 y X O
        let S' := Nat.mul (Nat.add y 1) S
        if search T c2 holes f (y :: X) Y y O' S' (Nat.mul y Pi) (candsA O' S' y) then
          search T c2 holes f X (y :: Y) N O S Pi r
        else false

theorem sound (T : FacTree) {m c2 : ℕ} {P : Finset ℕ} (C : Ctx P m c2)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens c2 X → S = succProd X → Pi = listProd X → 1 ≤ N →
      (∀ v ∈ cands c2 X N, dead T X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands c2 X N) →
      search T c2 holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    split_ifs at h with hup hlow hhole
    · exact up_kill C hs hup
    · exact low_kill C hs hlow
    · exact hh X Y N (inHoles_eq_true holes hhole) hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none T X Y _ l (by rw [listLen_eq_length]; exact Nat.lt_succ_self _) hnone
        refine sound T C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega)
          (fun v hv _ => hv) (fun v hv => hv) h (extend T C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some T X Y _ l y r hsome
        have hylt : y + 1 < 2 * N := lt_of_mem_cands (hII y hymem)
        obtain ⟨hy0, hyX, -, -⟩ := (dead_false_iff T X Y y).mp hyd
        dsimp only at h
        split_ifs at h with h1
        have hs' : St P X Y y := extend T C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy0
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons c2 y X (opens c2 X)) (Nat.mul (Nat.add y 1) (succProd X)) y =
              cands c2 (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound T C holes hh f (y :: X) Y y _ _ _ _ (opens_cons c2 y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h1 (incl hs' hy hyX)
        · exact sound T C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound (T : FacTree) {m c2 : ℕ} {P : Finset ℕ} (C : Ctx P m c2)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False)
    (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search T c2 holes f X Y N (opens c2 X) (succProd X) (listProd X) (cands c2 X N) = true) :
    St P X Y N → False :=
  sound T C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h

-- Section 7. Factor-witness BST and chunked kernel certificates for all three cases.

def facTree : FacTree :=
  (.node 55820887 563 (.node 3307963 353 (.node 516601 359 (.node 146431 127 (.node 101767 149 (.node 49141 157
  (.node 35143 113 (.node 24511 127 (.node 19321 139 .leaf .leaf) (.node 32761 181 .leaf .leaf)) (.node 47071
  103 (.node 38911 167 .leaf .leaf) .leaf)) (.node 79501 107 (.node 54463 107 (.node 50887 151 .leaf .leaf)
  .leaf) (.node 98303 197 (.node 98291 227 .leaf .leaf) .leaf))) (.node 114271 229 (.node 104647 227 (.node
  104641 269 (.node 101791 137 .leaf .leaf) .leaf) (.node 114151 211 (.node 105463 263 .leaf .leaf) .leaf))
  (.node 129343 211 (.node 123103 257 (.node 123061 109 .leaf .leaf) .leaf) (.node 141727 239 (.node 131407 331
  .leaf .leaf) .leaf)))) (.node 264703 151 (.node 195847 151 (.node 158911 367 (.node 155263 139 (.node 153031
  199 .leaf .leaf) (.node 155647 317 .leaf .leaf)) (.node 195583 131 (.node 180223 229 .leaf .leaf) .leaf))
  (.node 215071 449 (.node 196607 421 (.node 196093 157 .leaf .leaf) .leaf) (.node 242917 421 (.node 222583 103
  .leaf .leaf) .leaf))) (.node 360403 383 (.node 296671 241 (.node 292687 487 (.node 280387 257 .leaf .leaf)
  .leaf) (.node 309151 173 (.node 305317 211 .leaf .leaf) .leaf)) (.node 433933 293 (.node 417607 179 (.node
  392191 173 .leaf .leaf) .leaf) (.node 497353 419 (.node 448463 277 .leaf .leaf) .leaf))))) (.node 1245031 353
  (.node 971647 229 (.node 845311 887 (.node 728753 131 (.node 610663 313 (.node 584503 457 .leaf .leaf) (.node
  616711 149 .leaf .leaf)) (.node 835231 523 (.node 832651 109 .leaf .leaf) .leaf)) (.node 915953 673 (.node
  868981 181 (.node 854653 757 .leaf .leaf) .leaf) (.node 971623 401 (.node 916007 461 .leaf .leaf) .leaf)))
  (.node 1035583 137 (.node 1009213 211 (.node 975487 127 (.node 971743 881 .leaf .leaf) .leaf) (.node 1033471
  467 (.node 1033453 311 .leaf .leaf) .leaf)) (.node 1195903 331 (.node 1186687 523 (.node 1160017 283 .leaf
  .leaf) .leaf) (.node 1224211 227 (.node 1202911 211 .leaf .leaf) .leaf)))) (.node 2096767 233 (.node 1690111
  701 (.node 1539907 167 (.node 1457507 467 (.node 1398013 173 .leaf .leaf) (.node 1501183 1103 .leaf .leaf))
  (.node 1674367 547 (.node 1540093 271 .leaf .leaf) .leaf)) (.node 1924717 293 (.node 1709311 211 (.node
  1703623 509 .leaf .leaf) .leaf) (.node 1950967 479 (.node 1950847 127 .leaf .leaf) .leaf))) (.node 2464807 239
  (.node 2415967 751 (.node 2342911 157 (.node 2319781 149 .leaf .leaf) .leaf) (.node 2453383 1231 (.node
  2437957 313 .leaf .leaf) .leaf)) (.node 2883583 743 (.node 2775343 257 (.node 2555383 173 .leaf .leaf) .leaf)
  (.node 3145213 761 (.node 3133687 577 .leaf .leaf) .leaf)))))) (.node 16147303 1289 (.node 6814903 953 (.node
  4509247 269 (.node 3561463 379 (.node 3381247 1069 (.node 3358783 431 (.node 3348607 709 .leaf .leaf) (.node
  3379213 251 .leaf .leaf)) (.node 3429247 137 (.node 3415807 1171 .leaf .leaf) .leaf)) (.node 3998047 233
  (.node 3663607 103 (.node 3651523 317 .leaf .leaf) .leaf) (.node 4160773 113 (.node 4036831 877 .leaf .leaf)
  .leaf))) (.node 5143141 1559 (.node 4640071 941 (.node 4576573 2017 (.node 4535287 1091 .leaf .leaf) .leaf)
  (.node 4949767 457 (.node 4933441 173 .leaf .leaf) .leaf)) (.node 6290287 1019 (.node 6209767 103 (.node
  6159631 1607 .leaf .leaf) .leaf) (.node 6681823 199 (.node 6291407 1873 .leaf .leaf) .leaf)))) (.node 12302881
  541 (.node 9298423 643 (.node 7773823 673 (.node 7138051 1447 (.node 7067041 157 .leaf .leaf) (.node 7175423
  163 .leaf .leaf)) (.node 8387551 137 (.node 7960663 227 .leaf .leaf) .leaf)) (.node 11444221 2753 (.node
  9566503 541 (.node 9371647 2591 .leaf .leaf) .leaf) (.node 12023653 251 (.node 11930887 179 .leaf .leaf)
  .leaf))) (.node 13673791 113 (.node 12534751 113 (.node 12534733 449 (.node 12419551 907 .leaf .leaf) .leaf)
  (.node 13631461 557 (.node 13516861 2113 .leaf .leaf) .leaf)) (.node 13956751 607 (.node 13903711 359 (.node
  13716991 151 .leaf .leaf) .leaf) (.node 14165323 1987 (.node 14134027 293 .leaf .leaf) .leaf))))) (.node
  32042503 257 (.node 19733767 3803 (.node 18704383 1171 (.node 17612521 107 (.node 16775071 1447 (.node
  16646143 113 .leaf .leaf) (.node 16775167 1531 .leaf .leaf)) (.node 18036973 4241 (.node 17672593 199 .leaf
  .leaf) .leaf)) (.node 19448383 137 (.node 19246333 1259 (.node 19246321 1571 .leaf .leaf) .leaf) (.node
  19718527 2971 (.node 19541887 2357 .leaf .leaf) .leaf))) (.node 27000703 157 (.node 23068627 149 (.node
  20503543 2357 (.node 19799047 181 .leaf .leaf) .leaf) (.node 25160671 2531 (.node 25069567 1307 .leaf .leaf)
  .leaf)) (.node 28946431 1129 (.node 28328983 853 (.node 27259621 4007 .leaf .leaf) .leaf) (.node 31096831 5087
  (.node 29212003 769 .leaf .leaf) .leaf)))) (.node 44405107 107 (.node 37971943 173 (.node 33112063 3299 (.node
  32812603 947 (.node 32302111 131 .leaf .leaf) .leaf) (.node 33550207 761 (.node 33288223 887 .leaf .leaf)
  .leaf)) (.node 39007327 2383 (.node 38494207 211 (.node 38488063 257 .leaf .leaf) .leaf) (.node 39778303 2693
  (.node 39254143 199 .leaf .leaf) .leaf))) (.node 49678207 311 (.node 48833023 281 (.node 47825143 2213 (.node
  45088423 1213 .leaf .leaf) .leaf) (.node 49283071 3659 (.node 49276867 607 .leaf .leaf) .leaf)) (.node
  50323453 197 (.node 50323423 4099 (.node 50321407 2213 .leaf .leaf) .leaf) (.node 55614847 241 (.node 55058431
  179 .leaf .leaf) .leaf))))))) (.node 995091967 179 (.node 218076973 3229 (.node 106571371 109 (.node 79196191
  641 (.node 67096573 397 (.node 62187007 109 (.node 58291927 4591 (.node 56981863 1993 .leaf .leaf) (.node
  62186071 601 .leaf .leaf)) (.node 62430847 1567 (.node 62193247 593 .leaf .leaf) .leaf)) (.node 75943927 439
  (.node 72672031 179 (.node 68829181 3833 .leaf .leaf) .leaf) (.node 76975543 211 (.node 76545463 4987 .leaf
  .leaf) .leaf))) (.node 92273983 683 (.node 85338751 331 (.node 81313951 887 (.node 79196287 1913 .leaf .leaf)
  .leaf) (.node 90177277 113 (.node 90166441 2137 .leaf .leaf) .leaf)) (.node 100277887 1777 (.node 100126783
  8807 (.node 94019293 157 .leaf .leaf) .leaf) (.node 105854803 1451 (.node 100401151 131 .leaf .leaf) .leaf))))
  (.node 148466047 457 (.node 124387327 883 (.node 110116687 373 (.node 106909183 137 (.node 106904191 661 .leaf
  .leaf) (.node 109735201 6829 .leaf .leaf)) (.node 114220291 1021 (.node 111641791 647 .leaf .leaf) .leaf))
  (.node 134193151 1381 (.node 133168897 109 (.node 129208447 3257 .leaf .leaf) .leaf) (.node 144295807 11171
  (.node 134216671 229 .leaf .leaf) .leaf))) (.node 192389473 1493 (.node 156336127 5387 (.node 153951103 829
  (.node 149946367 113 .leaf .leaf) .leaf) (.node 178313887 113 (.node 170677357 337 .leaf .leaf) .leaf)) (.node
  200556541 331 (.node 200252803 1487 (.node 196868641 5351 .leaf .leaf) .leaf) (.node 218076871 1307 (.node
  213819391 113 .leaf .leaf) .leaf))))) (.node 536803327 5197 (.node 360710143 139 (.node 306146377 14447 (.node
  264568831 6691 (.node 226146133 6053 (.node 220402837 6007 .leaf .leaf) (.node 229591423 151 .leaf .leaf))
  (.node 282761503 10141 (.node 266337541 131 .leaf .leaf) .leaf)) (.node 312672223 137 (.node 307953661 10771
  (.node 306182143 839 .leaf .leaf) .leaf) (.node 317223901 15391 (.node 316785151 191 .leaf .leaf) .leaf)))
  (.node 427630591 563 (.node 401096671 1009 (.node 390662143 7841 (.node 384778213 487 .leaf .leaf) .leaf)
  (.node 401604607 127 (.node 401111551 2269 .leaf .leaf) .leaf)) (.node 436153951 277 (.node 432539647 227
  (.node 429924307 691 .leaf .leaf) .leaf) (.node 453218041 491 (.node 438940807 4951 .leaf .leaf) .leaf))))
  (.node 771227551 21841 (.node 633570271 1009 (.node 615841663 1289 (.node 577183231 109 (.node 536870911 233
  .leaf .leaf) .leaf) (.node 630990847 191 (.node 628619773 191 .leaf .leaf) .leaf)) (.node 645429493 1249
  (.node 634471423 401 (.node 634444477 829 .leaf .leaf) .leaf) (.node 769654783 211 (.node 721418911 487 .leaf
  .leaf) .leaf))) (.node 805175263 5059 (.node 787480423 103 (.node 787384447 571 (.node 771227647 109 .leaf
  .leaf) .leaf) (.node 802226167 191 (.node 788529151 1171 .leaf .leaf) .leaf)) (.node 872303743 271 (.node
  865079041 487 (.node 855261151 821 .leaf .leaf) .leaf) (.node 916062463 26261 (.node 872415223 547 .leaf
  .leaf) .leaf)))))) (.node 8521773151 2267 (.node 3420933631 431 (.node 1763221237 167 (.node 1253832703 6577
  (.node 1101266911 127 (.node 1073545183 1483 (.node 1049904511 149 .leaf .leaf) (.node 1073733631 8941 .leaf
  .leaf)) (.node 1224727423 359 (.node 1197079423 349 .leaf .leaf) .leaf)) (.node 1574960887 7607 (.node
  1476383347 4451 (.node 1301023231 613 .leaf .leaf) .leaf) (.node 1744830463 229 (.node 1610350591 839 .leaf
  .leaf) .leaf))) (.node 2952784381 2113 (.node 2463217663 631 (.node 2399141887 127 (.node 2147090431 7247
  .leaf .leaf) .leaf) (.node 2952766783 40993 (.node 2463529213 151 .leaf .leaf) .leaf)) (.node 3149921791 1123
  (.node 3078594913 103 (.node 3074418967 1951 .leaf .leaf) .leaf) (.node 3420627127 3659 (.node 3208896511
  44699 .leaf .leaf) .leaf)))) (.node 5047926271 18049 (.node 4294967293 9241 (.node 4233101311 761 (.node
  3941822263 109 (.node 3572536831 953 .leaf .leaf) (.node 3980367871 56821 .leaf .leaf)) (.node 4294443007
  33601 (.node 4294436863 21407 .leaf .leaf) .leaf)) (.node 4898422783 1129 (.node 4798283647 127 (.node
  4405067773 293 .leaf .leaf) .leaf) (.node 5002116781 1877 (.node 4927058431 113 .leaf .leaf) .leaf))) (.node
  6911688703 25097 (.node 6250594303 53197 (.node 6157226527 12619 (.node 5706230503 467 .leaf .leaf) .leaf)
  (.node 6842089213 107 (.node 6358802431 1447 .leaf .leaf) .leaf)) (.node 7145073631 1049 (.node 7047467263
  28463 (.node 6979308541 50647 .leaf .leaf) .leaf) (.node 7883644543 571 (.node 7236617071 13037 .leaf .leaf)
  .leaf))))) (.node 34355412991 131 (.node 13950255103 10939 (.node 12835618687 74713 (.node 10095852511 463
  (.node 8589868927 761 (.node 8588869633 1447 .leaf .leaf) (.node 9985875967 1319 .leaf .leaf)) (.node
  12499727857 157 (.node 11111713663 137 .leaf .leaf) .leaf)) (.node 13841268481 193 (.node 12882280447 8039
  (.node 12880658761 5003 .leaf .leaf) .leaf) (.node 13950228493 41491 (.node 13881797203 5791 .leaf .leaf)
  .leaf))) (.node 19971751927 157 (.node 19153270783 2293 (.node 15921471487 541 (.node 13958643583 421 .leaf
  .leaf) .leaf) (.node 19441639423 241 (.node 19193134591 74797 .leaf .leaf) .leaf)) (.node 27515157793 2143
  (.node 27368751103 89563 (.node 24592302463 62303 .leaf .leaf) .leaf) (.node 28580294527 2237 (.node
  27682537471 647 .leaf .leaf) .leaf)))) (.node 137421651967 28627 (.node 50465865727 190759 (.node 39943503871
  19661 (.node 39411482623 653 (.node 34359670783 33773 .leaf .leaf) .leaf) (.node 49257809287 163 (.node
  40383414271 353 .leaf .leaf) .leaf)) (.node 68710563871 373 (.node 64005171487 4549 (.node 54730820383 709
  .leaf .leaf) .leaf) (.node 79661123341 20627 (.node 68719345663 20897 .leaf .leaf) .leaf))) (.node
  403140829183 233 (.node 274877120383 1511 (.node 223204081663 331 (.node 137438953471 223 .leaf .leaf) .leaf)
  (.node 400036890937 252691 (.node 315291828223 7591 .leaf .leaf) .leaf)) (.node 646134628351 709 (.node
  549684363793 1109 (.node 442920599551 109 .leaf .leaf) .leaf) (.node 1785632129023 499507 (.node 926286984463
  113 .leaf .leaf) .leaf))))))))

-- Case 1 (c2 = 5, 2 chunks, 1,170 nodes)

def x1_3 : List ℕ := [13, 11, 7, 61, 31, 5]
def y1_3 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem d1_3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 5) : St P x1_3 y1_3 13 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x0_1 : List ℕ := [61, 31, 5]
def y0_1 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem d0_1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 5) : St P x0_1 y0_1 7 → False :=
  chunk_sound facTree C [(x1_3, y1_3, 13)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d1_3 C) 50 _ _ _ (by norm_num) (by decide +kernel)

-- Case 2 (c2 = 17, 35 chunks, 19,170 nodes)

def x2_18361 : List ℕ := [7, 5, 61, 31, 17]
def y2_18361 : List ℕ := [11, 3]

set_option maxHeartbeats 0 in
theorem d2_18361 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_18361 y2_18361 13 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_16114 : List ℕ := [157, 127, 103, 79, 43, 23, 13, 11, 7, 5, 61, 31, 17]
def y2_16114 : List ℕ := [19, 3]

set_option maxHeartbeats 0 in
theorem d2_16114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_16114 y2_16114 313 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_14280 : List ℕ := [6007, 3301, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_14280 : List ℕ := [5503, 1663, 1213, 1117, 151, 103, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_14280 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_14280 y2_14280 6007 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_12627 : List ℕ := [208807, 131071, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_12627 : List ℕ := [190753, 52201, 19423, 16381, 6007, 5503, 1213, 1117, 151, 103, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_12627 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_12627 y2_12627 208807 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_11656 : List ℕ := [208807, 190753, 131071, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 61, 31,
    17]
def y2_11656 : List ℕ := [262111, 52201, 19423, 16381, 6007, 5503, 1213, 1117, 151, 103, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_11656 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_11656 y2_11656 417613 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_11652 : List ℕ := [190753, 131071, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_11652 : List ℕ := [52201, 19423, 16381, 6007, 5503, 1213, 1117, 151, 103, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_11652 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_11652 y2_11652 190753 → False :=
  chunk_sound facTree C [(x2_11656, y2_11656, 417613)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_11656 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_11167 : List ℕ := [524287, 52201, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_11167 : List ℕ := [1689607, 1048573, 1048447, 262111, 190753, 131071, 19423, 16381, 6007, 5503, 1213,
    1117, 151, 103, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_11167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_11167 y2_11167 2097145 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_11155 : List ℕ := [52201, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_11155 : List ℕ := [190753, 131071, 19423, 16381, 6007, 5503, 1213, 1117, 151, 103, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_11155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_11155 y2_11155 208801 → False :=
  chunk_sound facTree C [(x2_11167, y2_11167, 2097145)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_11167 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_11141 : List ℕ := [1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_11141 : List ℕ := [6007, 5503, 1213, 1117, 151, 103, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_11141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_11141 y2_11141 6649 → False :=
  chunk_sound facTree C [(x2_11155, y2_11155, 208801), (x2_11652, y2_11652, 190753),
    (x2_12627, y2_12627, 208807)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_11155 C
    · exact d2_11652 C
    · exact d2_12627 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_11128 : List ℕ := [607, 127, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_11128 : List ℕ := [151, 103, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_11128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_11128 y2_11128 607 → False :=
  chunk_sound facTree C [(x2_11141, y2_11141, 6649), (x2_14280, y2_14280, 6007)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_11141 C
    · exact d2_14280 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_9989 : List ℕ := [19423, 16381, 8191, 607, 103, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_9989 : List ℕ := [13183, 5503, 1213, 823, 751, 151, 127, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_9989 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_9989 y2_9989 38845 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_9532 : List ℕ := [19423, 13183, 8191, 607, 103, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_9532 : List ℕ := [16381, 5503, 1213, 823, 751, 151, 127, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_9532 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_9532 y2_9532 38845 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_9244 : List ℕ := [607, 103, 47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_9244 : List ℕ := [151, 127, 37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_9244 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_9244 y2_9244 607 → False :=
  chunk_sound facTree C [(x2_9532, y2_9532, 38845), (x2_9989, y2_9989, 38845)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_9532 C
    · exact d2_9989 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_9236 : List ℕ := [47, 43, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_9236 : List ℕ := [37, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_9236 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_9236 y2_9236 93 → False :=
  chunk_sound facTree C [(x2_9244, y2_9244, 607), (x2_11128, y2_11128, 607)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_9244 C
    · exact d2_11128 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_7262 : List ℕ := [262111, 131071, 18541, 9133, 8191, 4567, 571, 191, 127, 73, 37, 19, 13, 11, 7, 5, 61,
    31, 17]
def y2_7262 : List ℕ := [73063, 16381, 9343, 131, 103, 47, 43, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_7262 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_7262 y2_7262 262111 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_7260 : List ℕ := [18541, 9133, 8191, 4567, 571, 191, 127, 73, 37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_7260 : List ℕ := [73063, 16381, 9343, 131, 103, 47, 43, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_7260 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_7260 y2_7260 74161 → False :=
  chunk_sound facTree C [(x2_7262, y2_7262, 262111)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_7262 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_6607 : List ℕ := [16381, 9133, 8191, 4567, 571, 191, 127, 73, 37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_6607 : List ℕ := [223087, 149503, 131071, 74167, 73063, 18541, 9343, 131, 103, 47, 43, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_6607 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_6607 y2_6607 262081 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_6515 : List ℕ := [571, 191, 127, 73, 37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_6515 : List ℕ := [131, 103, 47, 43, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_6515 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_6515 y2_6515 2281 → False :=
  chunk_sound facTree C [(x2_6607, y2_6607, 262081), (x2_7260, y2_7260, 74161)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_6607 C
    · exact d2_7260 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_5487 : List ℕ := [262111, 131071, 13183, 8191, 4201, 191, 103, 73, 37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_5487 : List ℕ := [149503, 16381, 9343, 823, 131, 127, 47, 43, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_5487 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_5487 y2_5487 262111 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_5467 : List ℕ := [191, 103, 73, 37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_5467 : List ℕ := [131, 127, 47, 43, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_5467 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_5467 y2_5467 191 → False :=
  chunk_sound facTree C [(x2_5487, y2_5487, 262111)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_5487 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_5460 : List ℕ := [37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_5460 : List ℕ := [47, 43, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_5460 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_5460 y2_5460 73 → False :=
  chunk_sound facTree C [(x2_5467, y2_5467, 191), (x2_6515, y2_6515, 2281)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_5467 C
    · exact d2_6515 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_4781 : List ℕ := [75181, 37591, 127, 47, 37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_4781 : List ℕ := [131071, 39103, 36607, 27823, 21163, 15391, 13441, 9397, 9151, 8191, 3847, 3301, 2287,
    1663, 1627, 1033, 751, 571, 103, 73, 43, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_4781 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_4781 y2_4781 150361 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_4597 : List ℕ := [127, 47, 37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_4597 : List ℕ := [3847, 3301, 2287, 1663, 1627, 1033, 751, 571, 103, 73, 43, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_4597 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_4597 y2_4597 4033 → False :=
  chunk_sound facTree C [(x2_4781, y2_4781, 150361)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_4781 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_3531 : List ℕ := [1663, 191, 43, 37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_3531 : List ℕ := [1117, 127, 103, 73, 47, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_3531 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_3531 y2_3531 1663 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_3524 : List ℕ := [43, 37, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_3524 : List ℕ := [127, 103, 73, 47, 23, 3]

set_option maxHeartbeats 0 in
theorem d2_3524 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_3524 y2_3524 169 → False :=
  chunk_sound facTree C [(x2_3531, y2_3531, 1663)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_3531 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_3512 : List ℕ := [19, 13, 11, 7, 5, 61, 31, 17]
def y2_3512 : List ℕ := [23, 3]

set_option maxHeartbeats 0 in
theorem d2_3512 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_3512 y2_3512 37 → False :=
  chunk_sound facTree C [(x2_3524, y2_3524, 169), (x2_4597, y2_4597, 4033), (x2_5460, y2_5460, 73),
    (x2_9236, y2_9236, 93)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_3524 C
    · exact d2_4597 C
    · exact d2_5460 C
    · exact d2_9236 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_1863 : List ℕ := [1663, 607, 367, 127, 23, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_1863 : List ℕ := [1213, 733, 571, 151, 103, 43, 37, 3]

set_option maxHeartbeats 0 in
theorem d2_1863 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_1863 y2_1863 3325 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_681 : List ℕ := [524287, 308101, 131071, 1213, 607, 367, 127, 23, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_681 : List ℕ := [1048573, 585727, 152671, 126151, 72643, 64591, 38167, 36607, 11743, 9151, 8191, 3301,
    2287, 1663, 733, 571, 151, 103, 43, 37, 3]

set_option maxHeartbeats 0 in
theorem d2_681 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_681 y2_681 2097145 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_670 : List ℕ := [131071, 1213, 607, 367, 127, 23, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_670 : List ℕ := [126151, 72643, 64591, 38167, 36607, 11743, 9151, 8191, 3301, 2287, 1663, 733, 571, 151,
    103, 43, 37, 3]

set_option maxHeartbeats 0 in
theorem d2_670 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_670 y2_670 131071 → False :=
  chunk_sound facTree C [(x2_681, y2_681, 2097145)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_681 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_520 : List ℕ := [1213, 607, 367, 127, 23, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_520 : List ℕ := [733, 571, 151, 103, 43, 37, 3]

set_option maxHeartbeats 0 in
theorem d2_520 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_520 y2_520 1213 → False :=
  chunk_sound facTree C [(x2_670, y2_670, 131071)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_670 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_422 : List ℕ := [127, 23, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_422 : List ℕ := [151, 103, 43, 37, 3]

set_option maxHeartbeats 0 in
theorem d2_422 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_422 y2_422 253 → False :=
  chunk_sound facTree C [(x2_520, y2_520, 1213), (x2_1863, y2_1863, 3325)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_520 C
    · exact d2_1863 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_12 : List ℕ := [23, 19, 13, 11, 7, 5, 61, 31, 17]
def y2_12 : List ℕ := [43, 37, 3]

set_option maxHeartbeats 0 in
theorem d2_12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_12 y2_12 89 → False :=
  chunk_sound facTree C [(x2_422, y2_422, 253)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_422 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_4 : List ℕ := [13, 11, 7, 5, 61, 31, 17]
def y2_4 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem d2_4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_4 y2_4 13 → False :=
  chunk_sound facTree C [(x2_12, y2_12, 89), (x2_3512, y2_3512, 37), (x2_16114, y2_16114, 313)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_12 C
    · exact d2_3512 C
    · exact d2_16114 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x2_1 : List ℕ := [5, 61, 31, 17]
def y2_1 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem d2_1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x2_1 y2_1 5 → False :=
  chunk_sound facTree C [(x2_4, y2_4, 13), (x2_18361, y2_18361, 13)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2_4 C
    · exact d2_18361 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x0_2 : List ℕ := [61, 31, 17]
def y0_2 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem d0_2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) : St P x0_2 y0_2 5 → False :=
  chunk_sound facTree C [(x2_1, y2_1, 5)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2_1 C) 50 _ _ _ (by norm_num) (by decide +kernel)

-- Case 3 (c2 = 257, 42 chunks, 24,160 nodes)

def x3_21406 : List ℕ := [191, 127, 103, 73, 47, 37, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_21406 : List ℕ := [23, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_21406 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_21406 y3_21406 191 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_21403 : List ℕ := [73, 47, 37, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_21403 : List ℕ := [23, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_21403 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_21403 y3_21403 73 → False :=
  chunk_sound facTree C [(x3_21406, y3_21406, 191)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_21406 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_19531 : List ℕ := [751, 733, 367, 151, 103, 47, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_19531 : List ℕ := [127, 37, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_19531 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_19531 y3_19531 751 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_17882 : List ℕ := [308101, 8191, 6007, 1471, 1213, 751, 607, 127, 103, 47, 23, 19, 13, 7, 5, 257, 61, 43,
    31, 11]
def y3_17882 : List ℕ := [262111, 210943, 131071, 26161, 16381, 13183, 823, 367, 151, 37, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_17882 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_17882 y3_17882 308101 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_17794 : List ℕ := [8191, 6007, 1471, 1213, 751, 607, 127, 103, 47, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_17794 : List ℕ := [26161, 16381, 13183, 823, 367, 151, 37, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_17794 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_17794 y3_17794 131041 → False :=
  chunk_sound facTree C [(x3_17882, y3_17882, 308101)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_17882 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_16560 : List ℕ := [19423, 16381, 13183, 11743, 8191, 607, 367, 127, 103, 47, 23, 19, 13, 7, 5, 257, 61,
    43, 31, 11]
def y3_16560 : List ℕ := [1213, 823, 751, 733, 151, 37, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_16560 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_16560 y3_16560 77689 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_16541 : List ℕ := [367, 127, 103, 47, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_16541 : List ℕ := [151, 37, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_16541 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_16541 y3_16541 367 → False :=
  chunk_sound facTree C [(x3_16560, y3_16560, 77689)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_16560 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_16537 : List ℕ := [127, 103, 47, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_16537 : List ℕ := [37, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_16537 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_16537 y3_16537 127 → False :=
  chunk_sound facTree C [(x3_16541, y3_16541, 367), (x3_17794, y3_17794, 131041)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_16541 C
    · exact d3_17794 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_16535 : List ℕ := [47, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_16535 : List ℕ := [37, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_16535 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_16535 y3_16535 93 → False :=
  chunk_sound facTree C [(x3_16537, y3_16537, 127), (x3_19531, y3_19531, 751)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_16537 C
    · exact d3_19531 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_12866 : List ℕ := [1202743, 1048573, 783421, 524287, 391711, 150343, 131071, 18793, 12241, 9397, 8191,
    6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_12866 : List ℕ := [1048447, 262111, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_12866 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_12866 y3_12866 1202743 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_12158 : List ℕ := [1202743, 1048447, 783421, 524287, 391711, 150343, 131071, 18793, 12241, 9397, 8191,
    6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_12158 : List ℕ := [1048573, 262111, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_12158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_12158 y3_12158 1202743 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_12125 : List ℕ := [783421, 524287, 391711, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663,
    1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_12125 : List ℕ := [262111, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_12125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_12125 y3_12125 783421 → False :=
  chunk_sound facTree C [(x3_12158, y3_12158, 1202743), (x3_12866, y3_12866, 1202743)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_12158 C
    · exact d3_12866 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_12124 : List ℕ := [524287, 391711, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733,
    383, 367, 127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_12124 : List ℕ := [262111, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_12124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_12124 y3_12124 524287 → False :=
  chunk_sound facTree C [(x3_12125, y3_12125, 783421)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_12125 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_11389 : List ℕ := [1048573, 524287, 262111, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663,
    1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_11389 : List ℕ := [524221, 391711, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_11389 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_11389 y3_11389 1048573 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_11118 : List ℕ := [262111, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383,
    367, 127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_11118 : List ℕ := [391711, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_11118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_11118 y3_11118 524221 → False :=
  chunk_sound facTree C [(x3_11389, y3_11389, 1048573)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_11389 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_10983 : List ℕ := [150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127,
    37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_10983 : List ℕ := [97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_10983 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_10983 y3_10983 150343 → False :=
  chunk_sound facTree C [(x3_11118, y3_11118, 524221), (x3_12124, y3_12124, 524287)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_11118 C
    · exact d3_12124 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_10217 : List ℕ := [131071, 97927, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127,
    37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_10217 : List ℕ := [24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_10217 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_10217 y3_10217 131071 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_10216 : List ℕ := [97927, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23,
    19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_10216 : List ℕ := [24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_10216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_10216 y3_10216 97927 → False :=
  chunk_sound facTree C [(x3_10217, y3_10217, 131071)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_10217 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_10215 : List ℕ := [18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13,
    7, 5, 257, 61, 43, 31, 11]
def y3_10215 : List ℕ := [24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_10215 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_10215 y3_10215 75169 → False :=
  chunk_sound facTree C [(x3_10216, y3_10216, 97927), (x3_10983, y3_10983, 150343)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_10216 C
    · exact d3_10983 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_9397 : List ℕ := [524287, 391711, 131071, 16381, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367,
    127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_9397 : List ℕ := [97927, 24481, 18793, 311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_9397 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_9397 y3_9397 524287 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_9323 : List ℕ := [3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_9323 : List ℕ := [311, 191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_9323 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_9323 y3_9323 6121 → False :=
  chunk_sound facTree C [(x3_9397, y3_9397, 524287), (x3_10215, y3_10215, 75169)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_9397 C
    · exact d3_10215 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_8497 : List ℕ := [8191, 1663, 367, 191, 127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_8497 : List ℕ := [733, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_8497 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_8497 y3_8497 8191 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_9288 : List ℕ := [127, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_9288 : List ℕ := [191, 137, 103, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_9288 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_9288 y3_9288 253 → False :=
  chunk_sound facTree C [(x3_9323, y3_9323, 6121)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_9323 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_7241 : List ℕ := [6121, 3061, 1531, 383, 367, 103, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_7241 : List ℕ := [823, 733, 191, 137, 127, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_7241 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_7241 y3_7241 6121 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_7014 : List ℕ := [103, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_7014 : List ℕ := [191, 137, 127, 73, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_7014 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_7014 y3_7014 205 → False :=
  chunk_sound facTree C [(x3_7241, y3_7241, 6121)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_7241 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_6010 : List ℕ := [131071, 9343, 8191, 4783, 383, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_6010 : List ℕ := [98047, 16381, 1663, 1531, 1471, 367, 311, 191, 137, 127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_6010 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_6010 y3_6010 131071 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_4451 : List ℕ := [11743, 9343, 8191, 367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_4451 : List ℕ := [16381, 8807, 7591, 6143, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_4451 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_4451 y3_4451 46969 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_4138 : List ℕ := [8807, 8191, 367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_4138 : List ℕ := [7591, 6143, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_4138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_4138 y3_4138 8807 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_4137 : List ℕ := [8191, 367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_4137 : List ℕ := [7591, 6143, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_4137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_4137 y3_4137 8191 → False :=
  chunk_sound facTree C [(x3_4138, y3_4138, 8807), (x3_4451, y3_4451, 46969)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_4138 C
    · exact d3_4451 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_2532 : List ℕ := [131071, 76333, 38167, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_2532 : List ℕ := [30367, 24571, 16381, 11743, 9343, 7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103,
    47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_2532 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_2532 y3_2532 131071 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_937 : List ℕ := [786271, 524287, 131071, 24571, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43,
    31, 11]
def y3_937 : List ℕ := [262111, 152671, 149503, 38167, 30367, 16381, 11743, 9343, 7591, 5693, 1663, 733, 383,
    311, 191, 137, 127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_937 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_937 y3_937 786271 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_1632 : List ℕ := [149503, 24571, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_1632 : List ℕ := [131071, 38167, 30367, 16381, 11743, 9343, 7591, 5693, 1663, 733, 383, 311, 191, 137,
    127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_1632 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_1632 y3_1632 149503 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_881 : List ℕ := [131071, 24571, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_881 : List ℕ := [38167, 30367, 16381, 11743, 9343, 7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103,
    47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_881 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_881 y3_881 131071 → False :=
  chunk_sound facTree C [(x3_937, y3_937, 786271)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_937 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_874 : List ℕ := [24571, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_874 : List ℕ := [16381, 11743, 9343, 7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_874 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_874 y3_874 24571 → False :=
  chunk_sound facTree C [(x3_881, y3_881, 131071), (x3_1632, y3_1632, 149503)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_881 C
    · exact d3_1632 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_871 : List ℕ := [8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_871 : List ℕ := [11743, 9343, 7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_871 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_871 y3_871 16381 → False :=
  chunk_sound facTree C [(x3_874, y3_874, 24571), (x3_2532, y3_2532, 131071)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_874 C
    · exact d3_2532 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_771 : List ℕ := [367, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_771 : List ℕ := [5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_771 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_771 y3_771 5857 → False :=
  chunk_sound facTree C [(x3_871, y3_871, 16381), (x3_4137, y3_4137, 8191)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_871 C
    · exact d3_4137 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_5916 : List ℕ := [383, 73, 37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_5916 : List ℕ := [367, 311, 191, 137, 127, 103, 47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_5916 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_5916 y3_5916 383 → False :=
  chunk_sound facTree C [(x3_6010, y3_6010, 131071)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_6010 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_714 : List ℕ := [37, 23, 19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_714 : List ℕ := [47, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_714 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_714 y3_714 73 → False :=
  chunk_sound facTree C [(x3_771, y3_771, 5857), (x3_5916, y3_5916, 383), (x3_7014, y3_7014, 205),
    (x3_8497, y3_8497, 8191), (x3_9288, y3_9288, 253)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_771 C
    · exact d3_5916 C
    · exact d3_7014 C
    · exact d3_8497 C
    · exact d3_9288 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_21400 : List ℕ := [19, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_21400 : List ℕ := [23, 17, 3]

set_option maxHeartbeats 0 in
theorem d3_21400 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_21400 y3_21400 37 → False :=
  chunk_sound facTree C [(x3_21403, y3_21403, 73)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_21403 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_5 : List ℕ := [17, 13, 7, 5, 257, 61, 43, 31, 11]
def y3_5 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem d3_5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_5 y3_5 17 → False :=
  chunk_sound facTree C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) 50 _ _ _ (by norm_num) (by decide +kernel)

def x3_4 : List ℕ := [13, 7, 5, 257, 61, 43, 31, 11]
def y3_4 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem d3_4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x3_4 y3_4 13 → False :=
  chunk_sound facTree C [(x3_5, y3_5, 17), (x3_714, y3_714, 73), (x3_16535, y3_16535, 93),
    (x3_21400, y3_21400, 37)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3_5 C
    · exact d3_714 C
    · exact d3_16535 C
    · exact d3_21400 C) 50 _ _ _ (by norm_num) (by decide +kernel)

def x0_3 : List ℕ := [257, 61, 43, 31, 11]
def y0_3 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem d0_3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) : St P x0_3 y0_3 5 → False :=
  chunk_sound facTree C [(x3_4, y3_4, 13)] (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3_4 C) 50 _ _ _ (by norm_num) (by decide +kernel)

-- Section 8. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H2 := by
  refine ⟨0, fun n hn hS he h262 _ _ _ hcases => False.elim ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3d : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, hn0⟩
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpos := hp'.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt2 : ¬ 2 ≤ n.factorization p := fun hge =>
      h3 ((hS p).mp ⟨hp', h2, (hp'.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E h262 hcases
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) Nat.prime_three) E
  have h61d : 61 ∣ 1 + 3 ^ 5 := by decide
  have h61P : 61 ∈ P := S7 61 (by norm_num) (by decide) (hn3 (by decide)) h61d
  have h31P : 31 ∈ P := S1 31 (by norm_num) (by decide) (hn3 (by decide)) 61 h61P (by decide)
  have h61c : ∀ p ∈ P, ¬ 61 ∣ p + 1 := S8 61 (by norm_num) (by decide) (hn3 (by decide)) h61d
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 6 ∣ 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := E ▸ (hd.mul_left _)
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases Nat.prime_three.dvd_mul.mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h4)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by decide
  have e2 : (3 ^ 5 : ℕ) = 243 := by decide
  rw [e1, e2] at E
  have mkCtx : ∀ c2, (∀ p ∈ P, ¬ c2 ∣ p + 1) → Ctx P m c2 := fun c2 hc2 =>
    { hP := hP
      E := E
      s1 := fun c hc hc2' hc3 p hp hd => S1 c hc hc2' (hn3 hc3) p hp hd
      s3 := fun c hc hc2' hc3 p hp p' hp' hd hd' => S3 c hc hc2' (hn3 hc3) p hp p' hp' hd hd'
      s6 := fun c hc hc2' hc3 p hp => S6 c hc hc2' (hn3 hc3) p hp
      h61 := h61c
      hc2 := hc2
      led := hled
      hm := by omega }
  rcases hcases with ⟨hm4, -, -⟩ | ⟨hm8, -, -⟩ | ⟨hm16, -, -, -, -⟩
  · have h5d : 5 ∣ 2 ^ m + 1 := by
      simpa [add_comm] using (by decide : 5 ∣ 1 + 2 ^ 2).trans (one_add_pow_dvd_of_odd_mul hm4)
    have h5P : 5 ∈ P := S2 5 (by norm_num) (by decide) (hn3 (by decide)) h5d
    have h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1 := S4 5 (by norm_num) (by decide) (hn3 (by decide)) h5d
    refine d0_1 (mkCtx 5 h5c) ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp7 => ?_⟩
    · simp only [x0_1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [y0_1, List.mem_singleton] at hy
      rw [hy]
      exact h3P
    · have hpp := (hP p hp).1
      have hp2 := (hP p hp).2
      interval_cases p <;> first
        | exact absurd rfl hp2
        | exact absurd hp h3P
        | decide
        | exact absurd hpp (by decide)
  · have h17d : 17 ∣ 2 ^ m + 1 := by
      simpa [add_comm] using (by decide : 17 ∣ 1 + 2 ^ 4).trans (one_add_pow_dvd_of_odd_mul hm8)
    have h17P : 17 ∈ P := S2 17 (by norm_num) (by decide) (hn3 (by decide)) h17d
    have h17c : ∀ p ∈ P, ¬ 17 ∣ p + 1 := S4 17 (by norm_num) (by decide) (hn3 (by decide)) h17d
    refine d0_2 (mkCtx 17 h17c) ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp5 => ?_⟩
    · simp only [x0_2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [y0_2, List.mem_singleton] at hy
      rw [hy]
      exact h3P
    · have hpp := (hP p hp).1
      have hp2 := (hP p hp).2
      interval_cases p <;> first
        | exact absurd rfl hp2
        | exact absurd hp h3P
        | exact absurd hpp (by decide)
  · have h257d : 257 ∣ 2 ^ m + 1 := by
      simpa [add_comm] using (by decide : 257 ∣ 1 + 2 ^ 8).trans (one_add_pow_dvd_of_odd_mul hm16)
    have h257P : 257 ∈ P := S2 257 (by norm_num) (by decide) (hn3 (by decide)) h257d
    have h257c : ∀ p ∈ P, ¬ 257 ∣ p + 1 := S4 257 (by norm_num) (by decide) (hn3 (by decide)) h257d
    have h43P : 43 ∈ P := S1 43 (by norm_num) (by decide) (hn3 (by decide)) 257 h257P (by decide)
    have h11P : 11 ∈ P := S1 11 (by norm_num) (by decide) (hn3 (by decide)) 43 h43P (by decide)
    refine d0_3 (mkCtx 257 h257c) ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp5 => ?_⟩
    · simp only [x0_3, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [y0_3, List.mem_singleton] at hy
      rw [hy]
      exact h3P
    · have hpp := (hP p hp).1
      have hp2 := (hP p hp).2
      interval_cases p <;> first
        | exact absurd rfl hp2
        | exact absurd hp h3P
        | exact absurd hpp (by decide)

end OMA.P_Erdos1052_z3_e5_loweven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H2 :=
  OMA.P_Erdos1052_z3_e5_loweven.step_proof
