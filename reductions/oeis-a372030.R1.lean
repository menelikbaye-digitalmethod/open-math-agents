import OMAStatements.S_oeis_a372030

/-! Eventual periodicity of the values of A372030 in the presence of an omission. -/

namespace OMA.R_oeis_a372030_R1
open OMA.S_oeis_a372030

-- Credit: @speech115
/-- If all larger values occur, the positive predecessor also occurs. -/
def H1 : Prop := ∀ v : ℕ, 0 < v →
    (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) → ∃ n : ℕ, 0 < n ∧ a n = v

/-- There are arbitrarily large represented multiples of each modulus at least three. -/
def H2 : Prop := ∀ p : ℕ, 3 ≤ p → ∀ T : ℕ, ∃ n : ℕ, 0 < n ∧ T ≤ a n ∧ p ∣ a n

section Proof

private theorem len (k : ℕ) : (terms k).length = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih]; omega

private theorem stable {i k l : ℕ} (hik : i < (terms k).length) (hkl : k ≤ l) :
    (terms l).getD i 0 = (terms k).getD i 0 := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [terms, List.getD_append _ _ _ _ (by rw [len] at hik ⊢; omega),ih]

private theorem read_at {i k : ℕ} (hi : i < (terms k).length) :
    (terms k).getD i 0 = a (i+1) := by
  unfold a
  simp only [Nat.add_sub_cancel]
  have h : i < (terms (i+1)).length := by rw [len]; omega
  rcases le_total k (i+1) with hc|hc
  · exact (stable hi hc).symm
  · exact stable h hc

private theorem seen_of_mem {x k : ℕ} (h : x ∈ terms k) : (x ∈ a '' Set.Ioi 0) := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  exact ⟨i+1,show 0 < i+1 by omega,(read_at hi).symm.trans ((List.getD_eq_getElem _ _ hi).trans he)⟩

private theorem old {i k : ℕ} (hi : i < (terms k).length) : a (i+1) ∈ terms k := by
  rw [← read_at hi, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _


private theorem choice_spec {k : ℕ} (hp : 0 < (terms k).getD k 0) :
    choose (terms k) (k+1) ∈ {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 0 < m + (terms k).getD k 0 ∧
      m + (terms k).getD k 0 ∉ terms k ∧ m + (terms k).getD k 0 ≠ m} := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 0 < m + (terms k).getD k 0 ∧
      m + (terms k).getD k 0 ∉ terms k ∧ m + (terms k).getD k 0 ≠ m})
  let bound := (terms k).toFinset.sup id
  have upper : ∀ m ∈ terms k, m ≤ bound := fun m hm =>
    Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)
  exact ⟨bound+1,by
    refine ⟨by omega,fun h => ?_,by omega,fun h => ?_,by omega⟩ <;> have := upper _ h <;> omega⟩

private theorem positive : ∀ k, ∀ x ∈ terms k, 0 < x := by
  intro k
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have hk : k < (terms k).length := by rw [len]; omega
    have hp : 0 < (terms k).getD k 0 := by
      rw [List.getD_eq_getElem _ _ hk]
      exact ih _ (List.getElem_mem _)
    have hc := choice_spec hp
    intro x hx
    simp only [terms,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|rfl|rfl
    · exact ih _ h
    · exact hc.1
    · exact hc.2.2.1

private theorem free_mem (k : ℕ) : choose (terms k) (k+1) ∈ terms (k+1) := by
  simp [terms]

private theorem small_seen (v : ℕ) :
    ∃ K, ∀ k ≥ K, ∀ x ≤ v, (x ∈ a '' Set.Ioi 0) → x ∈ terms k := by
  classical
  let stage (x : ℕ) := if h : (x ∈ a '' Set.Ioi 0) then Nat.find h else 0
  refine ⟨(Finset.range (v+1)).sup stage,?_⟩
  intro k hk x hx hs
  have hu := (Finset.le_sup (f := stage) (Finset.mem_range.mpr (by omega : x<v+1))).trans hk
  simp only [stage,dif_pos hs] at hu
  obtain ⟨hn,he⟩ := Nat.find_spec hs
  have hi : Nat.find hs - 1 < (terms k).length := by rw [len]; omega
  simpa only [Nat.sub_add_cancel hn,he] using old hi

theorem blocking {v : ℕ} (hv : 0<v) (hm : ¬(v ∈ a '' Set.Ioi 0)) :
    ∃ K, ∀ k ≥ K, v+a (k+1) ∈ terms k := by
  obtain ⟨K,hK⟩ := small_seen v
  refine ⟨K,?_⟩
  intro k hk
  have hlen : k < (terms k).length := by rw [len]; omega
  have hread := read_at hlen
  have hp : 0 < (terms k).getD k 0 := hread ▸ positive k _ (old hlen)
  have hc := choice_spec hp
  by_contra hn
  have legal : v ∈ {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 0 < m + (terms k).getD k 0 ∧
      m + (terms k).getD k 0 ∉ terms k ∧ m + (terms k).getD k 0 ≠ m} := by
    refine ⟨hv, fun h => hm (seen_of_mem h),by omega,?_,by omega⟩
    rwa [hread]
  have hle : choose (terms k) (k+1) ≤ v :=
    Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 0 < m + (terms k).getD k 0 ∧
      m + (terms k).getD k 0 ∉ terms k ∧ m + (terms k).getD k 0 ≠ m}) legal
  exact hc.2.1 (hK k hk _ hle (seen_of_mem (free_mem k)))

theorem forward {v : ℕ} (hv : 0<v) (hm : ¬(v ∈ a '' Set.Ioi 0)) :
    ∃ B, ∀ x ≥ B, (x ∈ a '' Set.Ioi 0) → ((x+v) ∈ a '' Set.Ioi 0) := by
  obtain ⟨K,hK⟩ := blocking hv hm
  let t := (terms K).toFinset.sup id
  refine ⟨t+1,?_⟩
  rintro x hx ⟨n,hn,he⟩
  have hlate : K ≤ n-1 := by
    by_contra! hearly
    have hi : n-1 < (terms K).length := by rw [len]; omega
    have hmem : x ∈ terms K := by simpa [Nat.sub_add_cancel hn,he] using old hi
    have hh : x ≤ t := Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem)
    omega
  have h := seen_of_mem (hK (n-1) hlate)
  simpa [Nat.sub_add_cancel hn,he,Nat.add_comm] using h

theorem periodic_of_forward {S : ℕ → Prop} {B v : ℕ} (hv : 0<v)
    (h : ∀ x ≥ B, S x → S (x+v)) :
    ∃ T, ∀ x ≥ T, S x ↔ S (x+v) := by
  classical
  let P (r y : ℕ) := B≤y ∧ y%v=r ∧ S y
  let first (r : ℕ) := if he : ∃ y, P r y then Nat.find he else 0
  let T := max B ((Finset.range v).sup first)
  refine ⟨T,?_⟩
  intro x hx
  have hBx : B≤x := (le_max_left ..).trans hx
  refine ⟨h x hBx,?_⟩
  intro hnext
  have hex : ∃ y, P (x%v) y := ⟨x+v,by simpa [P,Nat.add_mod] using
    (show B≤x+v ∧ S (x+v) from ⟨by omega,hnext⟩)⟩
  let y := Nat.find hex
  obtain ⟨hyB,hmod,hy⟩ := Nat.find_spec hex
  have hyx : y ≤ x := by
    have hs := Finset.le_sup (f := first) (Finset.mem_range.mpr (Nat.mod_lt x hv))
    simpa [first,hex,y] using (hs.trans ((le_max_right ..).trans hx))
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hyx).mp hmod
  have step (k : ℕ) : S (y+v*k) := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact h _ (by dsimp [y]; omega) ih
  have he : x=y+v*j := by omega
  rw [he]
  exact step j

theorem omitted_period {v : ℕ} (hv : 0<v) (hm : ¬(v ∈ a '' Set.Ioi 0)) :
    ∃ T, ∀ x ≥ T, (x ∈ a '' Set.Ioi 0) ↔ ((x+v) ∈ a '' Set.Ioi 0) := by
  obtain ⟨B,h⟩ := forward hv hm
  exact periodic_of_forward hv h


private theorem period_sub {p q : ℕ} (hp : (∃ T : ℕ, ∀ x ≥ T, (x ∈ a '' Set.Ioi 0) ↔ ((x+p) ∈ a '' Set.Ioi 0))) (hq : (∃ T : ℕ, ∀ x ≥ T, (x ∈ a '' Set.Ioi 0) ↔ ((x+q) ∈ a '' Set.Ioi 0))) (hle : p≤q) :
    (∃ T : ℕ, ∀ x ≥ T, (x ∈ a '' Set.Ioi 0) ↔ (x+(q-p) ∈ a '' Set.Ioi 0)) := by
  obtain ⟨N,hN⟩ := hp
  obtain ⟨M,hM⟩ := hq
  refine ⟨max N M,?_⟩
  intro x hx
  have a := hM x (by omega)
  have b := hN (x+(q-p)) (by omega)
  rw [show x+(q-p)+p=x+q by omega] at b
  exact a.trans b.symm

private theorem divides_period {p : ℕ} (hp : 0<p) (hper : (∃ T : ℕ, ∀ x ≥ T, (x ∈ a '' Set.Ioi 0) ↔ ((x+p) ∈ a '' Set.Ioi 0)))
    (hmin : ∀ q, 0<q → (∃ T : ℕ, ∀ x ≥ T, (x ∈ a '' Set.Ioi 0) ↔ ((x+q) ∈ a '' Set.Ioi 0)) → p≤q) :
    ∀ q, (∃ T : ℕ, ∀ x ≥ T, (x ∈ a '' Set.Ioi 0) ↔ ((x+q) ∈ a '' Set.Ioi 0)) → p ∣ q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    by_cases hz : q=0
    · simp [hz]
    have hle := hmin q (by omega) hq
    have hdiv := ih (q-p) (by omega) (period_sub hper hq hle)
    simpa only [Nat.sub_add_cancel hle] using dvd_add hdiv (dvd_refl p)

private theorem free_large (B : ℕ) :
    ∃ K, ∀ k ≥ K, B < choose (terms k) (k+1) := by
  obtain ⟨K,hK⟩ := small_seen B
  refine ⟨K,?_⟩
  intro k hk
  have hi : k < (terms k).length := by rw [len]; omega
  have hp : 0 < (terms k).getD k 0 := (read_at hi) ▸ positive k _ (old hi)
  by_contra! h
  exact (choice_spec hp).2.1 (hK k hk _ h (seen_of_mem (free_mem k)))

/-- If omissions are unbounded, their tail is exactly the multiples of one modulus. -/
theorem missing_multiples (hinf : ∀ N, ∃ v ≥ N, ¬(v ∈ a '' Set.Ioi 0)) :
    ∃ p ≥ 3, (∀ v, 0<v → ¬(v ∈ a '' Set.Ioi 0) → p ∣ v) ∧ ∃ T, ∀ x ≥ T, ¬(x ∈ a '' Set.Ioi 0) ↔ p ∣ x := by
  classical
  obtain ⟨v,hv,hm⟩ := hinf 1
  have hex : ∃ q, 0<q ∧ (∃ T : ℕ, ∀ x ≥ T, (x ∈ a '' Set.Ioi 0) ↔ ((x+q) ∈ a '' Set.Ioi 0)) := ⟨v,hv,omitted_period hv hm⟩
  let p := Nat.find hex
  obtain ⟨hp,hper⟩ := Nat.find_spec hex
  have hdiv : ∀ w, 0<w → ¬(w ∈ a '' Set.Ioi 0) → p ∣ w := by
    intro w hw hn
    exact divides_period hp hper (fun q hq hh => Nat.find_min' hex ⟨hq,hh⟩)
      w (omitted_period hw hn)
  obtain ⟨N,hN⟩ := hper
  obtain ⟨T,hT,hole⟩ := hinf (N+1)
  have hTd := hdiv T (by omega) hole
  have tail : ∀ x ≥ T, ¬(x ∈ a '' Set.Ioi 0) ↔ p ∣ x := by
    intro x hx
    refine ⟨hdiv x (by omega),?_⟩
    intro hd
    obtain ⟨j,hj⟩ := Nat.dvd_sub hd hTd
    have miss (i : ℕ) : ¬((T+p*i) ∈ a '' Set.Ioi 0) := by
      induction i with
      | zero => simpa using hole
      | succ i ih =>
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact fun h => ih ((hN _ (by omega)).mpr h)
    exact (show x=T+p*j by omega) ▸ miss j
  obtain ⟨K,hK⟩ := free_large T
  obtain ⟨J,hJ⟩ := free_large (max T ((terms K).toFinset.sup id))
  let y := choose (terms J) (J+1)
  have hy : (y ∈ a '' Set.Ioi 0) := seen_of_mem (free_mem J)
  have hybig := hJ J le_rfl
  change max T ((terms K).toFinset.sup id) < y at hybig
  obtain ⟨n,hn,hen⟩ := hy
  have hnK : K ≤ n-1 := by
    by_contra! hc
    have hi : n-1 < (terms K).length := by rw [len]; omega
    have hmem : y ∈ terms K := by simpa [Nat.sub_add_cancel hn,hen] using old hi
    have hu : y ≤ (terms K).toFinset.sup id := Finset.le_sup (f:=id) (List.mem_toFinset.mpr hmem)
    omega
  let k := n-1
  let m := choose (terms k) (k+1)
  have hmT : T < m := hK k hnK
  have hread : (terms k).getD k 0=y := by
    rw [read_at (show k<(terms k).length by rw [len]; omega)]
    simpa [k,Nat.sub_add_cancel hn] using hen
  have hs : ((m+y) ∈ a '' Set.Ioi 0) := by
    apply seen_of_mem (k:=k+1)
    rw [terms]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr (by rw [op,hread])))
  have hmy : ¬ p ∣ m+y := fun d => (tail _ (by omega)).mpr d hs
  have hmd : ¬ p ∣ m := fun d => (tail _ (by omega)).mpr d (seen_of_mem (free_mem k))
  have hyd : ¬ p ∣ y := fun d => (tail _ (by omega)).mpr d ⟨n,hn,hen⟩
  refine ⟨p,?_,hdiv,T,tail⟩
  by_contra! h
  have h12 : p=1 ∨ p=2 := by omega
  rcases h12 with h1|h2
  · simp [h1] at hmd
  · rw [h2] at hmd hyd hmy
    omega

private theorem nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have hi : k < (terms k).length := by rw [len]; omega
    have hp : 0 < (terms k).getD k 0 := (read_at hi) ▸ positive k _ (old hi)
    have h := choice_spec hp
    rw [terms,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · simpa [op,eq_comm] using h.2.2.2.2
    · intro z hz y hy he
      rcases List.mem_cons.mp hy with hy|hy
      · exact h.2.1 ((he.trans hy) ▸ hz)
      · apply h.2.2.2.1
        simpa only [he,List.mem_singleton.mp hy,op] using hz

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372030.main := by
  intro descent multiples
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change 0 < i at hi
    have hi' : i-1 < (terms i).length := by rw [len]; omega
    change 0 < a i
    simpa only [Nat.sub_add_cancel hi] using positive i _ (old hi')
  · intro i hi j hj he
    change 0 < i at hi
    change 0 < j at hj
    have hi' : i-1 < (terms (i+j)).length := by rw [len]; omega
    have hj' : j-1 < (terms (i+j)).length := by rw [len]; omega
    have hij := (List.getD_inj (fallback:=0) hi' hj' (nodup _)).mp (by
      simpa only [read_at hi',read_at hj',Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using he)
    omega
  · intro x hx
    change 0 < x at hx
    change (x ∈ a '' Set.Ioi 0)
    by_contra miss
    have above : ∀ N, ∃ w ≥ N, 0 < w ∧ ¬(w ∈ a '' Set.Ioi 0) := by
      intro N
      induction N with
      | zero => exact ⟨x,by omega,hx,miss⟩
      | succ N ih =>
        obtain ⟨w,hw,hpos,hole⟩ := ih
        by_contra! h
        apply hole
        apply descent w hpos
        intro v hv
        exact h v (by omega) (by omega)
    obtain ⟨p,hp,_,T,tail⟩ := missing_multiples (fun N => by
      obtain ⟨w,hw,_,hm⟩ := above N
      exact ⟨w,hw,hm⟩)
    obtain ⟨n,hn,hT,hd⟩ := multiples p hp T
    exact (tail _ hT).mpr hd ⟨n,hn,rfl⟩

end Proof
end OMA.R_oeis_a372030_R1
