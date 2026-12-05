import OMAStatements.S_oeis_a089696

namespace MagnanimousProduct


end MagnanimousProduct

namespace MagnanimousProduct





def value (w : List ℕ) : ℕ := Nat.ofDigits 10 w.reverse


end MagnanimousProduct

/-! Finite congruence certificates for products of decimal chunks plus one. -/

namespace MagnanimousProduct.Table










end MagnanimousProduct.Table

/-! A good pair in every disjoint window of four digits forces a repeated pair. -/

namespace MagnanimousProduct





end MagnanimousProduct

/-! # Finiteness under every decimal cut product followed by addition of one -/

namespace MagnanimousProduct

def admissible (w : List ℕ) : Prop :=
  ∀ bs : List (List ℕ), bs.flatten=w → (∀ c ∈ bs, c≠[]) → ((bs.map value).prod+1).Prime

private theorem flatten_singles (w : List ℕ) : (w.map (fun a => [a])).flatten=w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [List.flatten_cons,ih]

theorem no_zero {w : List ℕ} (h : admissible w) : 0 ∉ w := by
  let bs := w.map (fun a => [a])
  have hf : bs.flatten=w := flatten_singles w
  have hn : ∀ c ∈ bs, c≠[] := by simp [bs]
  have hp := h bs hf hn
  have hmap : bs.map value=w := by simp [bs,List.map_map,Function.comp_def,value]
  rw [hmap] at hp
  intro hz
  have hz' := List.prod_eq_zero hz
  exact Nat.not_prime_one (by simpa [hz'] using hp)



end MagnanimousProduct

namespace ProductEnumeration
open MagnanimousProduct

def CutProduct (w : List ℕ) (v : ℕ) : Prop :=
  ∃ bs : List (List ℕ), bs.flatten = w ∧ (∀ c ∈ bs, c ≠ []) ∧ (bs.map value).prod = v

private theorem value_append (a b : List ℕ) :
    value (a ++ b) = value b + 10 ^ b.length * value a := by
  simp [value,List.reverse_append,Nat.ofDigits_append]

/-- The trailing block has value divisible by p. All closed blocks have nonzero
product modulo p. A new digit either extends the trailing block or closes it. -/
private theorem split_prefix {p : ℕ} (hp : p.Prime) (pre : List ℕ) :
    ∃ (bs : List (List ℕ)) (z : List ℕ),
      bs.flatten ++ z = pre ∧ (∀ c ∈ bs, c ≠ []) ∧ ¬ p ∣ (bs.map value).prod ∧ p ∣ value z := by
  induction pre using List.reverseRecOn with
  | nil => exact ⟨[],[],rfl,by simp,by simpa using hp.not_dvd_one,by simp [value]⟩
  | append_singleton pre d ih =>
    obtain ⟨bs,z,hf,hn,hu,hz⟩ := ih
    have hh : value (z ++ [d]) = d + 10 * value z := by simp [value,Nat.ofDigits_cons]
    have hz' : p ∣ 10 * value z := dvd_mul_of_dvd_right hz _
    by_cases hd : p ∣ d
    · exact ⟨bs,z++[d],by simp [←hf],hn,hu,hh ▸ dvd_add hd hz'⟩
    · have hz'' : ¬p ∣ value (z++[d]) := by
        rw [hh]
        intro hb
        exact hd ((Nat.dvd_add_iff_left hz').mpr hb)
      refine ⟨bs++[z++[d]],[],by simp [←hf],?_,?_,by simp [value]⟩
      · intro c hc
        rcases List.mem_append.mp hc with hm|hm
        · exact hn c hm
        · obtain rfl : c = z++[d] := by simpa using hm
          simp
      · simpa only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
          hp.dvd_mul,not_or] using And.intro hu hz''

private theorem lift_product {w z : List ℕ} {v p : ℕ} (bs : List (List ℕ))
    (hn : ∀ c ∈ bs, c ≠ []) (hw : w ≠ []) (h : CutProduct w v)
    (hz : ∀ c : List ℕ, c ≠ [] → p ∣ 10 ^ c.length * value z) :
    ∃ t, CutProduct ((bs.flatten ++ z) ++ w) t ∧ (bs.map value).prod * v ≤ t ∧
      t % p = ((bs.map value).prod * v) % p := by
  obtain ⟨cs,hf,hcs,hv⟩ := h
  cases cs with
  | nil => exact (hw (by simpa using hf.symm)).elim
  | cons c cs =>
    have hc := hcs c (by simp)
    let t := (bs.map value).prod * (value (z++c) * (cs.map value).prod)
    refine ⟨t,⟨bs++(z++c)::cs,?_,?_,by simp [t]⟩,?_,?_⟩
    · simp [←hf,List.append_assoc]
    · intro d hm
      rcases List.mem_append.mp hm with hm|hm
      · exact hn d hm
      · rcases List.mem_cons.mp hm with rfl|hm
        · simpa using fun h : z=[] ∧ c=[] => hc h.2
        · exact hcs d (by simp [hm])
    · simp only [List.map_cons,List.prod_cons] at hv
      rw [←hv]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by rw [value_append]; omega))
    · obtain ⟨j,hj⟩ := hz c hc
      simp only [List.map_cons,List.prod_cons] at hv
      rw [←hv]
      have he : t = (bs.map value).prod * (value c * (cs.map value).prod) +
          p * ((bs.map value).prod * j * (cs.map value).prod) := by
        simp only [t,value_append,hj]
        ring
      simp [he]

private theorem reject {p t : ℕ} {w : List ℕ} (hp : p.Prime) (ht : p ≤ t)
    (hm : (t+1)%p=0) (h : CutProduct w t) : ¬ admissible w := by
  obtain ⟨cs,hf,hn,rfl⟩ := h
  intro ha
  rcases (ha cs hf hn).eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hm) with h|h
  · exact hp.ne_one h
  · omega

theorem blocked_prime {p : ℕ} {w : List ℕ} (hp : p.Prime) (hw : w ≠ [])
    (h : ∀ a : ℕ, 0<a → a<p → ∃ v : ℕ, CutProduct w v ∧ p≤v ∧ (a*v+1)%p=0)
    (pre : List ℕ) : ¬admissible (pre++w) := by
  obtain ⟨bs,z,hf,hn,hu,hz⟩ := split_prefix hp pre
  let a := (bs.map value).prod
  change ¬p ∣ a at hu
  have hpos : 0<a := Nat.pos_of_ne_zero (fun he => hu (by rw [he]; exact dvd_zero _))
  have ham : 0<a%p := Nat.pos_of_ne_zero (fun he => hu (Nat.dvd_of_mod_eq_zero he))
  obtain ⟨v,hv,hle,hm⟩ := h (a%p) ham (Nat.mod_lt _ hp.pos)
  obtain ⟨t,ht,hlt,htm⟩ := lift_product bs hn hw hv (fun c _ => dvd_mul_of_dvd_right hz _)
  have hgood : (t+1)%p=0 := by
    change Nat.ModEq p t (a*v) at htm
    have he := (htm.trans ((Nat.mod_modEq a p).symm.mul_right v)).add_right 1
    exact Eq.trans he hm
  rw [←hf]
  exact reject hp (hle.trans ((Nat.le_mul_of_pos_left v hpos).trans hlt)) hgood ht

theorem blocked_five {w : List ℕ} (hw : w ≠ [])
    (h : ∃ v : ℕ, CutProduct w v ∧ 5≤v ∧ (v+1)%5=0)
    (pre : List ℕ) : ¬admissible (pre++w) := by
  obtain ⟨v,hv,hle,hm⟩ := h
  have hz (c : List ℕ) (hc : c≠[]) : 5 ∣ 10^c.length * value pre := by
    cases c with
    | nil => contradiction
    | cons d ds =>
      simp only [List.length_cons,pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 5∣10) _) _
  obtain ⟨t,ht,hlt,htm⟩ := lift_product [] (by simp) hw hv hz
  simp only [List.map_nil,List.prod_nil,one_mul,List.flatten_nil,List.nil_append] at ht hlt htm
  exact reject (by decide : Nat.Prime 5) (hle.trans hlt)
    (by calc (t+1)%5 = (t%5+1)%5 := by simp
             _ = (v+1)%5 := by rw [htm]; simp
             _ = 0 := hm) ht

end ProductEnumeration

namespace ProductEnumeration
open MagnanimousProduct

/-- Prepend the digit as a singleton, or join it to the first existing block. -/
private def prependCut (a : ℕ) (bs : List (List ℕ)) : List (List (List ℕ)) :=
  ([a] :: bs) :: match bs with
    | [] => []
    | c :: cs => [(a :: c) :: cs]

def allProductCuts : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | a :: w => (allProductCuts w).flatMap (prependCut a)

private theorem mem_allProductCuts {w : List ℕ} {bs : List (List ℕ)} (hf : bs.flatten = w)
    (hn : ∀ b ∈ bs, b ≠ []) : bs ∈ allProductCuts w := by
  induction w generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [allProductCuts]
    | cons b bs =>
      have hb := hn b (by simp)
      simp only [List.flatten_cons, List.append_eq_nil_iff] at hf
      exact (hb hf.1).elim
  | cons a w ih =>
    cases bs with
    | nil => simp at hf
    | cons b bs =>
      have hb := hn b (by simp)
      have hs : ∀ c ∈ bs, c ≠ [] := fun c hc => hn c (by simp [hc])
      cases b with
      | nil => exact (hb rfl).elim
      | cons b rest =>
        simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hf
        obtain ⟨rfl, hrest⟩ := hf
        apply List.mem_flatMap.mpr
        cases rest with
        | nil =>
          refine ⟨bs, ih (by simpa using hrest) hs, ?_⟩
          simp [prependCut]
        | cons d ds =>
          have htail : ∀ c ∈ (d :: ds) :: bs, c ≠ [] := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact List.cons_ne_nil _ _
            · exact hs c hc
          refine ⟨(d :: ds) :: bs, ih (by simpa using hrest) htail, ?_⟩
          simp [prependCut]


private theorem allProductCuts_valid {w : List ℕ} {bs : List (List ℕ)}
    (h : bs ∈ allProductCuts w) : bs.flatten=w ∧ ∀ b ∈ bs, b ≠ [] := by
  induction w generalizing bs with
  | nil =>
    simp only [allProductCuts,List.mem_singleton] at h
    subst bs
    simp
  | cons a w ih =>
    obtain ⟨t,ht,hb⟩ := List.mem_flatMap.mp h
    obtain ⟨hf,hn⟩ := ih ht
    cases t with
    | nil =>
      simp only [prependCut,List.mem_singleton] at hb
      subst bs
      simp_all
    | cons c cs =>
      simp only [prependCut,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl
      · simp_all
      · refine ⟨congrArg (List.cons a) hf, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact List.cons_ne_nil _ _
        · exact hn b (List.mem_cons_of_mem _ hb)

def cutValues (w : List ℕ) : List ℕ :=
  (allProductCuts w).map fun bs => (bs.map value).prod

theorem mem_cutValues {w : List ℕ} {v : ℕ} :
    v ∈ cutValues w ↔ ∃ bs : List (List ℕ),
      bs.flatten=w ∧ (∀ c∈bs, c≠[]) ∧ (bs.map value).prod=v := by
  constructor
  · intro h
    obtain ⟨bs,hb,hv⟩ := List.mem_map.mp h
    obtain ⟨hf,hn⟩ := allProductCuts_valid hb
    exact ⟨bs,hf,hn,hv⟩
  · rintro ⟨bs,hf,hn,hv⟩
    exact List.mem_map.mpr ⟨bs,mem_allProductCuts hf hn,hv⟩

def termList : List ℕ :=
  [1,2,4,6,12,16,22,28,36,52,58,66,82,112,136,166,256,352,556,562,586,616,652,658]

end ProductEnumeration

namespace ProductEnumeration
open MagnanimousProduct

def moduli : List ℕ := [2,3,7,11,13,17,19]

/-- Test each possible nonzero multiplier of the suffix product. -/
def covers (p : ℕ) (vs : List ℕ) : Bool :=
  decide (p ≤ vs.length+1) && (List.range (p-1)).all fun j =>
    vs.any fun v => decide (p ≤ v) && ((j+1)*v+1)%p == 0

def five (vs : List ℕ) : Bool :=
  vs.any fun v => decide (5 ≤ v) && (v+1)%5 == 0

def blocked (w : List ℕ) : Bool :=
  let vs := cutValues w
  five vs || moduli.any (fun p => covers p vs)

def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29]

def compositeWitness (v : ℕ) : Bool :=
  divisors.any fun d => decide (1 < d ∧ d < v+1) && (v+1)%d == 0

def terminal (w : List ℕ) : Bool :=
  termList.contains (value w) || (cutValues w).any compositeWitness

end ProductEnumeration

namespace ProductEnumeration
open MagnanimousProduct

private theorem moduli_prime {p : ℕ} (hp : p ∈ moduli) : p.Prime := by
  simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem blocked_sound {w : List ℕ} (hw : w ≠ []) (h : blocked w = true)
    (pre : List ℕ) : ¬admissible (pre++w) := by
  rcases Bool.or_eq_true_iff.mp h with hf | hm
  · obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp hf
    have hh' : 5 ≤ v ∧ (v+1)%5=0 := by simpa using hh
    exact blocked_five hw ⟨v,mem_cutValues.mp hv,hh'⟩ pre
  · obtain ⟨p,hp,hc⟩ := List.any_eq_true.mp hm
    apply blocked_prime (moduli_prime hp) hw _ pre
    intro a ha ha'
    have hj : a-1 ∈ List.range (p-1) := List.mem_range.mpr (by omega)
    have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ hj
    obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp hx
    have hh' : p ≤ v ∧ ((a-1+1)*v+1)%p = 0 := by simpa using hh
    rw [show a-1+1=a by omega] at hh'
    exact ⟨v,mem_cutValues.mp hv,hh'⟩

theorem terminal_sound {w : List ℕ} (ht : terminal w = true) (ha : admissible w) :
    value w ∈ termList := by
  rcases Bool.or_eq_true_iff.mp ht with hm | hc
  · simpa using hm
  · obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp hc
    obtain ⟨bs,hf,hn,e⟩ := mem_cutValues.mp hv
    have hprime := ha bs hf hn
    rw [e] at hprime
    obtain ⟨d,_,hd⟩ := List.any_eq_true.mp hh
    have : (1 < d ∧ d < v+1) ∧ (v+1)%d=0 := by simpa using hd
    exact ((Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero this.2)).elim
      (fun he => (by omega : False).elim) (fun he => (by omega : False).elim)

end ProductEnumeration

namespace ProductEnumeration
open MagnanimousProduct

def walk (blocked terminal : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, w => if blocked w then true else terminal w && false
  | k+1, w => if blocked w then true else terminal w &&
      ([1,2,3,4,5,6,7,8,9] : List ℕ).all (fun d => walk blocked terminal k (d::w))

/-- A closed suffix tree covers every length of prefix, including prefixes longer
than its recursion depth: every path at exhausted fuel must be blocked. -/
theorem walk_sound {blocked terminal : List ℕ → Bool} {terms : List ℕ}
    (hblock : ∀ {w : List ℕ}, w ≠ [] → blocked w = true → ∀ pre, ¬admissible (pre++w))
    (hterm : ∀ {w : List ℕ}, terminal w = true → admissible w → value w ∈ terms)
    (pre : List ℕ) (hd : ∀ d ∈ pre, d ∈ ([1,2,3,4,5,6,7,8,9] : List ℕ)) :
    ∀ (k : ℕ) (w : List ℕ), w≠[] → admissible (pre++w) →
      walk blocked terminal k w = true → value (pre++w) ∈ terms := by
  induction pre using List.reverseRecOn with
  | nil =>
    intro k w hw ha hc
    simp only [List.nil_append] at ha ⊢
    cases hb : blocked w
    · cases k <;> simp [walk,hb] at hc
      exact hterm hc.1 ha
    · exact (hblock hw hb [] (by simpa using ha)).elim
  | append_singleton pre d ih =>
    intro k w hw ha hc
    cases hb : blocked w
    · cases k with
      | zero => simp [walk,hb] at hc
      | succ k =>
        have hh := List.all_eq_true.mp ((Bool.and_eq_true_iff.mp
          (by simpa only [walk,hb,Bool.false_eq_true,if_false] using hc)).2)
        have hd' := hd d (by simp)
        have hpre : ∀ x ∈ pre, x ∈ ([1,2,3,4,5,6,7,8,9] : List ℕ) :=
          fun x hx => hd x (List.mem_append_left _ hx)
        simpa [List.append_assoc] using ih hpre k (d::w) (List.cons_ne_nil _ _) 
          (by simpa [List.append_assoc] using ha) (hh d hd')
    · exact (hblock hw hb _ ha).elim

theorem nat_mem_of_checked_roots {blocked terminal : List ℕ → Bool} {terms : List ℕ}
    (hblock : ∀ {w : List ℕ}, w ≠ [] → blocked w = true → ∀ pre, ¬admissible (pre++w))
    (hterm : ∀ {w : List ℕ}, terminal w = true → admissible w → value w ∈ terms)
    {k : ℕ} (hroots : ∀ d ∈ ([1,2,3,4,5,6,7,8,9] : List ℕ), walk blocked terminal k [d] = true)
    {n : ℕ} (hn : 0<n) (ha : admissible (Nat.digits 10 n).reverse) : n∈terms := by
  have hv : value (Nat.digits 10 n).reverse = n := by simp [value,Nat.ofDigits_digits]
  have hz : 0 ∉ (Nat.digits 10 n).reverse := no_zero ha
  have hd (x : ℕ) (hx : x∈Nat.digits 10 n) : x ∈ ([1,2,3,4,5,6,7,8,9] : List ℕ) := by
    have hlt := Nat.digits_lt_base (by decide : 1<10) hx
    have hne : x ≠ 0 := fun e => hz (List.mem_reverse.mpr (e ▸ hx))
    interval_cases x <;> simp_all
  cases he : Nat.digits 10 n with
  | nil => exact ((Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne') he).elim
  | cons d ds =>
    rw [he,List.reverse_cons] at ha hv
    rw [he] at hd
    apply hv ▸ walk_sound hblock hterm ds.reverse _ k [d] (by simp) ha (hroots d (hd d (by simp)))
    exact fun x hx => hd x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx))

end ProductEnumeration

namespace ProductEnumeration

private theorem allExtensions {k : ℕ} {w : List ℕ}
    (checks : ∀ d : Fin 9, walk blocked terminal k ((d.val + 1) :: w) = true) :
    ([1,2,3,4,5,6,7,8,9] : List ℕ).all (fun d => walk blocked terminal k (d::w)) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  have range : 0 < d ∧ d ≤ 9 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have index : d - 1 + 1 = d := by omega
  simpa only [index] using checks ⟨d - 1, by omega⟩

private theorem suffix1 : walk blocked terminal 7 [1] = true := by
  decide +kernel

private theorem extensions12 (d : Fin 9) :
    walk blocked terminal 5 ((d.val + 1) :: [1,2]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix12 : walk blocked terminal 6 [1,2] = true := by
  have hb : blocked [1,2] = false := by decide +kernel
  have ht : terminal [1,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions12

private theorem suffix22 : walk blocked terminal 6 [2,2] = true := by
  decide +kernel

private theorem extensions32 (d : Fin 9) :
    walk blocked terminal 5 ((d.val + 1) :: [3,2]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix32 : walk blocked terminal 6 [3,2] = true := by
  have hb : blocked [3,2] = false := by decide +kernel
  have ht : terminal [3,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions32

private theorem suffix42 : walk blocked terminal 6 [4,2] = true := by
  decide +kernel

private theorem suffix152 : walk blocked terminal 5 [1,5,2] = true := by
  decide +kernel

private theorem suffix252 : walk blocked terminal 5 [2,5,2] = true := by
  decide +kernel

private theorem extensions352 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [3,5,2]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix352 : walk blocked terminal 5 [3,5,2] = true := by
  have hb : blocked [3,5,2] = false := by decide +kernel
  have ht : terminal [3,5,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions352

private theorem suffix452 : walk blocked terminal 5 [4,5,2] = true := by
  decide +kernel

private theorem suffix552 : walk blocked terminal 5 [5,5,2] = true := by
  decide +kernel

private theorem extensions652 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [6,5,2]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix652 : walk blocked terminal 5 [6,5,2] = true := by
  have hb : blocked [6,5,2] = false := by decide +kernel
  have ht : terminal [6,5,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions652

private theorem suffix752 : walk blocked terminal 5 [7,5,2] = true := by
  decide +kernel

private theorem suffix852 : walk blocked terminal 5 [8,5,2] = true := by
  decide +kernel

private theorem extensions952 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [9,5,2]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix952 : walk blocked terminal 5 [9,5,2] = true := by
  have hb : blocked [9,5,2] = false := by decide +kernel
  have ht : terminal [9,5,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions952

private theorem suffix52 : walk blocked terminal 6 [5,2] = true := by
  have hb : blocked [5,2] = false := by decide +kernel
  have ht : terminal [5,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix152, suffix252, suffix352, suffix452, suffix552, suffix652, suffix752, suffix852, suffix952, Bool.and_self]

private theorem suffix162 : walk blocked terminal 5 [1,6,2] = true := by
  decide +kernel

private theorem suffix262 : walk blocked terminal 5 [2,6,2] = true := by
  decide +kernel

private theorem suffix362 : walk blocked terminal 5 [3,6,2] = true := by
  decide +kernel

private theorem suffix462 : walk blocked terminal 5 [4,6,2] = true := by
  decide +kernel

private theorem extensions562 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [5,6,2]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix562 : walk blocked terminal 5 [5,6,2] = true := by
  have hb : blocked [5,6,2] = false := by decide +kernel
  have ht : terminal [5,6,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions562

private theorem suffix662 : walk blocked terminal 5 [6,6,2] = true := by
  decide +kernel

private theorem suffix762 : walk blocked terminal 5 [7,6,2] = true := by
  decide +kernel

private theorem suffix862 : walk blocked terminal 5 [8,6,2] = true := by
  decide +kernel

private theorem suffix962 : walk blocked terminal 5 [9,6,2] = true := by
  decide +kernel

private theorem suffix62 : walk blocked terminal 6 [6,2] = true := by
  have hb : blocked [6,2] = false := by decide +kernel
  have ht : terminal [6,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix162, suffix262, suffix362, suffix462, suffix562, suffix662, suffix762, suffix862, suffix962, Bool.and_self]

private theorem suffix72 : walk blocked terminal 6 [7,2] = true := by
  decide +kernel

private theorem extensions82 (d : Fin 9) :
    walk blocked terminal 5 ((d.val + 1) :: [8,2]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix82 : walk blocked terminal 6 [8,2] = true := by
  have hb : blocked [8,2] = false := by decide +kernel
  have ht : terminal [8,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions82

private theorem suffix192 : walk blocked terminal 5 [1,9,2] = true := by
  decide +kernel

private theorem suffix292 : walk blocked terminal 5 [2,9,2] = true := by
  decide +kernel

private theorem suffix392 : walk blocked terminal 5 [3,9,2] = true := by
  decide +kernel

private theorem suffix492 : walk blocked terminal 5 [4,9,2] = true := by
  decide +kernel

private theorem suffix592 : walk blocked terminal 5 [5,9,2] = true := by
  decide +kernel

private theorem extensions692 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [6,9,2]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix692 : walk blocked terminal 5 [6,9,2] = true := by
  have hb : blocked [6,9,2] = false := by decide +kernel
  have ht : terminal [6,9,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions692

private theorem suffix792 : walk blocked terminal 5 [7,9,2] = true := by
  decide +kernel

private theorem suffix892 : walk blocked terminal 5 [8,9,2] = true := by
  decide +kernel

private theorem extensions992 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [9,9,2]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix992 : walk blocked terminal 5 [9,9,2] = true := by
  have hb : blocked [9,9,2] = false := by decide +kernel
  have ht : terminal [9,9,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions992

private theorem suffix92 : walk blocked terminal 6 [9,2] = true := by
  have hb : blocked [9,2] = false := by decide +kernel
  have ht : terminal [9,2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix192, suffix292, suffix392, suffix492, suffix592, suffix692, suffix792, suffix892, suffix992, Bool.and_self]

private theorem suffix2 : walk blocked terminal 7 [2] = true := by
  have hb : blocked [2] = false := by decide +kernel
  have ht : terminal [2] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix12, suffix22, suffix32, suffix42, suffix52, suffix62, suffix72, suffix82, suffix92, Bool.and_self]

private theorem suffix3 : walk blocked terminal 7 [3] = true := by
  decide +kernel

private theorem suffix4 : walk blocked terminal 7 [4] = true := by
  decide +kernel

private theorem suffix5 : walk blocked terminal 7 [5] = true := by
  decide +kernel

private theorem extensions16 (d : Fin 9) :
    walk blocked terminal 5 ((d.val + 1) :: [1,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix16 : walk blocked terminal 6 [1,6] = true := by
  have hb : blocked [1,6] = false := by decide +kernel
  have ht : terminal [1,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions16

private theorem suffix126 : walk blocked terminal 5 [1,2,6] = true := by
  decide +kernel

private theorem suffix226 : walk blocked terminal 5 [2,2,6] = true := by
  decide +kernel

private theorem suffix326 : walk blocked terminal 5 [3,2,6] = true := by
  decide +kernel

private theorem suffix426 : walk blocked terminal 5 [4,2,6] = true := by
  decide +kernel

private theorem extensions526 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [5,2,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix526 : walk blocked terminal 5 [5,2,6] = true := by
  have hb : blocked [5,2,6] = false := by decide +kernel
  have ht : terminal [5,2,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions526

private theorem suffix626 : walk blocked terminal 5 [6,2,6] = true := by
  decide +kernel

private theorem suffix726 : walk blocked terminal 5 [7,2,6] = true := by
  decide +kernel

private theorem suffix826 : walk blocked terminal 5 [8,2,6] = true := by
  decide +kernel

private theorem suffix926 : walk blocked terminal 5 [9,2,6] = true := by
  decide +kernel

private theorem suffix26 : walk blocked terminal 6 [2,6] = true := by
  have hb : blocked [2,6] = false := by decide +kernel
  have ht : terminal [2,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix126, suffix226, suffix326, suffix426, suffix526, suffix626, suffix726, suffix826, suffix926, Bool.and_self]

private theorem suffix136 : walk blocked terminal 5 [1,3,6] = true := by
  decide +kernel

private theorem suffix236 : walk blocked terminal 5 [2,3,6] = true := by
  decide +kernel

private theorem suffix336 : walk blocked terminal 5 [3,3,6] = true := by
  decide +kernel

private theorem suffix436 : walk blocked terminal 5 [4,3,6] = true := by
  decide +kernel

private theorem suffix536 : walk blocked terminal 5 [5,3,6] = true := by
  decide +kernel

private theorem extensions636 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [6,3,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix636 : walk blocked terminal 5 [6,3,6] = true := by
  have hb : blocked [6,3,6] = false := by decide +kernel
  have ht : terminal [6,3,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions636

private theorem suffix736 : walk blocked terminal 5 [7,3,6] = true := by
  decide +kernel

private theorem suffix836 : walk blocked terminal 5 [8,3,6] = true := by
  decide +kernel

private theorem suffix936 : walk blocked terminal 5 [9,3,6] = true := by
  decide +kernel

private theorem suffix36 : walk blocked terminal 6 [3,6] = true := by
  have hb : blocked [3,6] = false := by decide +kernel
  have ht : terminal [3,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix136, suffix236, suffix336, suffix436, suffix536, suffix636, suffix736, suffix836, suffix936, Bool.and_self]

private theorem suffix46 : walk blocked terminal 6 [4,6] = true := by
  decide +kernel

private theorem suffix156 : walk blocked terminal 5 [1,5,6] = true := by
  decide +kernel

private theorem suffix256 : walk blocked terminal 5 [2,5,6] = true := by
  decide +kernel

private theorem extensions356 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [3,5,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix356 : walk blocked terminal 5 [3,5,6] = true := by
  have hb : blocked [3,5,6] = false := by decide +kernel
  have ht : terminal [3,5,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions356

private theorem suffix456 : walk blocked terminal 5 [4,5,6] = true := by
  decide +kernel

private theorem extensions556 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [5,5,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix556 : walk blocked terminal 5 [5,5,6] = true := by
  have hb : blocked [5,5,6] = false := by decide +kernel
  have ht : terminal [5,5,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions556

private theorem suffix1656 : walk blocked terminal 4 [1,6,5,6] = true := by
  decide +kernel

private theorem suffix2656 : walk blocked terminal 4 [2,6,5,6] = true := by
  decide +kernel

private theorem suffix3656 : walk blocked terminal 4 [3,6,5,6] = true := by
  decide +kernel

private theorem suffix4656 : walk blocked terminal 4 [4,6,5,6] = true := by
  decide +kernel

private theorem suffix5656 : walk blocked terminal 4 [5,6,5,6] = true := by
  decide +kernel

private theorem extensions6656 (d : Fin 9) :
    walk blocked terminal 3 ((d.val + 1) :: [6,6,5,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix6656 : walk blocked terminal 4 [6,6,5,6] = true := by
  have hb : blocked [6,6,5,6] = false := by decide +kernel
  have ht : terminal [6,6,5,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions6656

private theorem suffix7656 : walk blocked terminal 4 [7,6,5,6] = true := by
  decide +kernel

private theorem suffix8656 : walk blocked terminal 4 [8,6,5,6] = true := by
  decide +kernel

private theorem suffix9656 : walk blocked terminal 4 [9,6,5,6] = true := by
  decide +kernel

private theorem suffix656 : walk blocked terminal 5 [6,5,6] = true := by
  have hb : blocked [6,5,6] = false := by decide +kernel
  have ht : terminal [6,5,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix1656, suffix2656, suffix3656, suffix4656, suffix5656, suffix6656, suffix7656, suffix8656, suffix9656, Bool.and_self]

private theorem suffix756 : walk blocked terminal 5 [7,5,6] = true := by
  decide +kernel

private theorem suffix856 : walk blocked terminal 5 [8,5,6] = true := by
  decide +kernel

private theorem suffix956 : walk blocked terminal 5 [9,5,6] = true := by
  decide +kernel

private theorem suffix56 : walk blocked terminal 6 [5,6] = true := by
  have hb : blocked [5,6] = false := by decide +kernel
  have ht : terminal [5,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix156, suffix256, suffix356, suffix456, suffix556, suffix656, suffix756, suffix856, suffix956, Bool.and_self]

private theorem suffix166 : walk blocked terminal 5 [1,6,6] = true := by
  decide +kernel

private theorem extensions266 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [2,6,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix266 : walk blocked terminal 5 [2,6,6] = true := by
  have hb : blocked [2,6,6] = false := by decide +kernel
  have ht : terminal [2,6,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions266

private theorem suffix366 : walk blocked terminal 5 [3,6,6] = true := by
  decide +kernel

private theorem suffix466 : walk blocked terminal 5 [4,6,6] = true := by
  decide +kernel

private theorem extensions566 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [5,6,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix566 : walk blocked terminal 5 [5,6,6] = true := by
  have hb : blocked [5,6,6] = false := by decide +kernel
  have ht : terminal [5,6,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions566

private theorem extensions666 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [6,6,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix666 : walk blocked terminal 5 [6,6,6] = true := by
  have hb : blocked [6,6,6] = false := by decide +kernel
  have ht : terminal [6,6,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions666

private theorem suffix766 : walk blocked terminal 5 [7,6,6] = true := by
  decide +kernel

private theorem suffix866 : walk blocked terminal 5 [8,6,6] = true := by
  decide +kernel

private theorem suffix966 : walk blocked terminal 5 [9,6,6] = true := by
  decide +kernel

private theorem suffix66 : walk blocked terminal 6 [6,6] = true := by
  have hb : blocked [6,6] = false := by decide +kernel
  have ht : terminal [6,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix166, suffix266, suffix366, suffix466, suffix566, suffix666, suffix766, suffix866, suffix966, Bool.and_self]

private theorem extensions76 (d : Fin 9) :
    walk blocked terminal 5 ((d.val + 1) :: [7,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix76 : walk blocked terminal 6 [7,6] = true := by
  have hb : blocked [7,6] = false := by decide +kernel
  have ht : terminal [7,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions76

private theorem extensions86 (d : Fin 9) :
    walk blocked terminal 5 ((d.val + 1) :: [8,6]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix86 : walk blocked terminal 6 [8,6] = true := by
  have hb : blocked [8,6] = false := by decide +kernel
  have ht : terminal [8,6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions86

private theorem suffix96 : walk blocked terminal 6 [9,6] = true := by
  decide +kernel

private theorem suffix6 : walk blocked terminal 7 [6] = true := by
  have hb : blocked [6] = false := by decide +kernel
  have ht : terminal [6] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix16, suffix26, suffix36, suffix46, suffix56, suffix66, suffix76, suffix86, suffix96, Bool.and_self]

private theorem suffix7 : walk blocked terminal 7 [7] = true := by
  decide +kernel

private theorem suffix18 : walk blocked terminal 6 [1,8] = true := by
  decide +kernel

private theorem extensions28 (d : Fin 9) :
    walk blocked terminal 5 ((d.val + 1) :: [2,8]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix28 : walk blocked terminal 6 [2,8] = true := by
  have hb : blocked [2,8] = false := by decide +kernel
  have ht : terminal [2,8] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions28

private theorem suffix38 : walk blocked terminal 6 [3,8] = true := by
  decide +kernel

private theorem suffix48 : walk blocked terminal 6 [4,8] = true := by
  decide +kernel

private theorem extensions58 (d : Fin 9) :
    walk blocked terminal 5 ((d.val + 1) :: [5,8]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix58 : walk blocked terminal 6 [5,8] = true := by
  have hb : blocked [5,8] = false := by decide +kernel
  have ht : terminal [5,8] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions58

private theorem suffix168 : walk blocked terminal 5 [1,6,8] = true := by
  decide +kernel

private theorem suffix268 : walk blocked terminal 5 [2,6,8] = true := by
  decide +kernel

private theorem suffix368 : walk blocked terminal 5 [3,6,8] = true := by
  decide +kernel

private theorem suffix468 : walk blocked terminal 5 [4,6,8] = true := by
  decide +kernel

private theorem suffix568 : walk blocked terminal 5 [5,6,8] = true := by
  decide +kernel

private theorem extensions668 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [6,6,8]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix668 : walk blocked terminal 5 [6,6,8] = true := by
  have hb : blocked [6,6,8] = false := by decide +kernel
  have ht : terminal [6,6,8] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions668

private theorem suffix768 : walk blocked terminal 5 [7,6,8] = true := by
  decide +kernel

private theorem suffix868 : walk blocked terminal 5 [8,6,8] = true := by
  decide +kernel

private theorem suffix968 : walk blocked terminal 5 [9,6,8] = true := by
  decide +kernel

private theorem suffix68 : walk blocked terminal 6 [6,8] = true := by
  have hb : blocked [6,8] = false := by decide +kernel
  have ht : terminal [6,8] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix168, suffix268, suffix368, suffix468, suffix568, suffix668, suffix768, suffix868, suffix968, Bool.and_self]

private theorem suffix78 : walk blocked terminal 6 [7,8] = true := by
  decide +kernel

private theorem suffix88 : walk blocked terminal 6 [8,8] = true := by
  decide +kernel

private theorem suffix198 : walk blocked terminal 5 [1,9,8] = true := by
  decide +kernel

private theorem suffix298 : walk blocked terminal 5 [2,9,8] = true := by
  decide +kernel

private theorem suffix398 : walk blocked terminal 5 [3,9,8] = true := by
  decide +kernel

private theorem suffix498 : walk blocked terminal 5 [4,9,8] = true := by
  decide +kernel

private theorem suffix598 : walk blocked terminal 5 [5,9,8] = true := by
  decide +kernel

private theorem extensions698 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [6,9,8]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix698 : walk blocked terminal 5 [6,9,8] = true := by
  have hb : blocked [6,9,8] = false := by decide +kernel
  have ht : terminal [6,9,8] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions698

private theorem suffix798 : walk blocked terminal 5 [7,9,8] = true := by
  decide +kernel

private theorem suffix898 : walk blocked terminal 5 [8,9,8] = true := by
  decide +kernel

private theorem extensions998 (d : Fin 9) :
    walk blocked terminal 4 ((d.val + 1) :: [9,9,8]) = true := by
  fin_cases d <;> decide +kernel

private theorem suffix998 : walk blocked terminal 5 [9,9,8] = true := by
  have hb : blocked [9,9,8] = false := by decide +kernel
  have ht : terminal [9,9,8] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, Bool.true_and]
  exact allExtensions extensions998

private theorem suffix98 : walk blocked terminal 6 [9,8] = true := by
  have hb : blocked [9,8] = false := by decide +kernel
  have ht : terminal [9,8] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix198, suffix298, suffix398, suffix498, suffix598, suffix698, suffix798, suffix898, suffix998, Bool.and_self]

private theorem suffix8 : walk blocked terminal 7 [8] = true := by
  have hb : blocked [8] = false := by decide +kernel
  have ht : terminal [8] = true := by decide +kernel
  rw [walk,hb]
  simp only [Bool.false_eq_true, if_false, ht, List.all_cons, List.all_nil, suffix18, suffix28, suffix38, suffix48, suffix58, suffix68, suffix78, suffix88, suffix98, Bool.and_self]

private theorem suffix9 : walk blocked terminal 7 [9] = true := by
  decide +kernel

theorem checked_roots : ∀ d ∈ ([1,2,3,4,5,6,7,8,9] : List ℕ),
    walk blocked terminal 7 [d] = true := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact suffix1
  · exact suffix2
  · exact suffix3
  · exact suffix4
  · exact suffix5
  · exact suffix6
  · exact suffix7
  · exact suffix8
  · exact suffix9


end ProductEnumeration

namespace ProductEnumeration
open MagnanimousProduct

private theorem terms_pass :
    termList.all (fun n => decide (0 < n) &&
      (cutValues (Nat.digits 10 n).reverse).all (fun v => decide (v+1).Prime)) = true := by
  decide +kernel

theorem admissible_of_mem_terms {n : ℕ} (hn : n ∈ termList) :
    0 < n ∧ admissible (Nat.digits 10 n).reverse := by
  have ht := List.all_eq_true.mp terms_pass _ hn
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  refine ⟨ht.1, ?_⟩
  intro bs hf he
  have hv := mem_cutValues.mpr ⟨bs,hf,he,rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp ht.2 _ hv)

end ProductEnumeration

/-! # All positive decimal integers in OEIS A089696 -/
namespace ProductEnumeration
open MagnanimousProduct

theorem classification (n : ℕ) :
    (0<n ∧ admissible (Nat.digits 10 n).reverse) ↔ n∈termList := by
  refine ⟨?_,admissible_of_mem_terms⟩
  rintro ⟨hn,ha⟩
  exact nat_mem_of_checked_roots blocked_sound terminal_sound checked_roots hn ha



end ProductEnumeration

theorem OMA.solution : type_of% @OMA.S_oeis_a089696.main := by
  apply (Finset.finite_toSet ProductEnumeration.termList.toFinset).subset
  intro n hn
  exact List.mem_toFinset.mpr ((ProductEnumeration.classification n).mp hn)
