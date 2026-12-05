import OMAStatements.S_oeis_a281409

/-!
# Reduction of eventual linearity in A281409

A tail with difference d greater than one always admits a smaller unused
divisor of the sum of the preceding two terms. That divisor lies outside the
tail's residue class modulo d. Unit tails are exactly those that reach a
finite prefix with consecutive last terms, all smaller odd terms present,
and the value two below the maximum present somewhere in the prefix.
-/

namespace GreedyDivisibility

open OMA.S_oeis_a281409

private theorem greedy_injective {a : ℕ → ℕ} {seed : ℕ} (ha : Greedy a seed) :
    Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with hij | h | hji
  · exact False.elim ((ha.2 j (by omega)).1.2.1 i hij he)
  · exact h
  · exact False.elim ((ha.2 i (by omega)).1.2.1 j hji he.symm)

private theorem wide_candidate {x d B : ℕ} (hx : 0 < x) (hd : 2 ≤ d) :
    ∃ i c : ℕ, B < c ∧ c < x+d*i+2*d ∧ c%d ≠ x%d ∧
      c ∣ 2*(x+d*i)+d := by
  by_cases hd2 : d = 2
  · subst d
    refine ⟨B+1, x+2*(B+1)+1, by omega, by omega, by omega, ?_⟩
    exact ⟨2, by ring⟩
  let L := 2*x+d
  let N := B+L+3
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hsize : 2*N ≤ 2*d*N := by
    exact Nat.mul_le_mul_right N (by omega)
  by_cases hr : x%d = 1
  · let c := 2*d*N-1
    have hcSize : B+L+2 ≤ c := by dsimp [c,N] at *; omega
    have hcBase : L ≤ c := by omega
    let i := N*(c-L)
    have hi : 2*N ≤ i := by
      dsimp [i]
      simpa [Nat.mul_comm] using (Nat.mul_le_mul_left N (show 2 ≤ c-L by omega))
    have hcOne : c+1 = 2*d*N := by dsimp [c]; omega
    refine ⟨i,c,by omega,?_,?_,?_⟩
    · have hmul : d*(2*N) ≤ d*i := Nat.mul_le_mul_left _ hi
      have hmul' : c+1 ≤ d*i := by
        calc
          c+1 = 2*d*N := hcOne
          _ = d*(2*N) := by ring
          _ ≤ d*i := hmul
      omega
    · have hform : c = d*(2*N-1)+(d-1) := by
        have hcProd : 2*d*N = d*(2*N) := by ring
        have he : 2*N = (2*N-1)+1 := by dsimp [N]; omega
        have hsplit : d*(2*N) = d*(2*N-1)+d := by
          conv_lhs => rw [he, Nat.mul_add, Nat.mul_one]
        dsimp [c]
        rw [hcProd, hsplit]
        omega
      rw [hform, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : d-1 < d), hr]
      omega
    · refine ⟨c-L+1, ?_⟩
      have hs : c-L+L=c := Nat.sub_add_cancel hcBase
      calc
        2*(x+d*i)+d = L + (2*d*N)*(c-L) := by dsimp [i,L]; ring
        _ = L+(c+1)*(c-L) := by rw [hcOne]
        _ = c*(c-L)+((c-L)+L) := by ring
        _ = c*(c-L+1) := by rw [hs]; ring
  · let c := 2*d*N+1
    let i := L*N
    have hsize' : B < c := by dsimp [c,N] at *; omega
    refine ⟨i,c,hsize',?_,?_,⟨L,?_⟩⟩
    · have hi : 2*N ≤ i := Nat.mul_le_mul_right _ hL
      have hmul : d*(2*N) ≤ d*i := Nat.mul_le_mul_left _ hi
      have he : c = d*(2*N)+1 := by dsimp [c]; ring
      omega
    · have he : c = d*(2*N)+1 := by dsimp [c]; ring
      rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
      exact Ne.symm hr
    · dsimp [i,c,L]
      ring

private theorem eventual_increment_one {a : ℕ → ℕ} {seed start d : ℕ}
    (ha : Greedy a seed) (hseed : 0 < seed)
    (h : ∀ i ≥ start, a (i+1) = a i+d) : d = 1 := by
  have hinj := greedy_injective ha
  have hd : 0 < d := Nat.pos_of_ne_zero (by
    intro h0
    have he := h start le_rfl
    rw [h0,Nat.add_zero] at he
    have := hinj he
    omega)
  by_contra hne
  have hd2 : 2 ≤ d := by omega
  have hform (i : ℕ) : a (start+i) = a start+d*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show start+(i+1)=start+i+1 by omega, h _ (by omega), ih, Nat.mul_succ]
      omega
  have hpos : 0 < a start := by
    by_cases hs : start=0
    · rw [hs, ha.1]
      exact hseed
    · exact (ha.2 start (by omega)).1.1
  let B := (Finset.range start).sup a
  obtain ⟨i,c,hBc,hsmall,hr,hdvd⟩ := wide_candidate hpos hd2 (B := B)
  have hnew (j : ℕ) (hj : j < start+i+2) : a j ≠ c := by
    intro he
    by_cases hj0 : j < start
    · have hb : a j ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr hj0)
      omega
    · have heq : j = start+(j-start) := by omega
      have hm : a j % d = a start % d := by
        conv_lhs => rw [heq, hform, Nat.add_mul_mod_self_left]
      exact hr (he ▸ hm)
  have hstep := ha.2 (start+i+2) (by omega)
  have hAdm : Admissible a (start+i+2) c := by
    refine ⟨by omega,hnew,fun _ => Or.inr (Or.inr ?_)⟩
    rw [show start+i+2-2=start+i by omega, show start+i+2-1=start+(i+1) by omega,
      hform, hform, Nat.mul_succ]
    convert hdvd using 1 <;> ring
  have hle := hstep.2 hAdm
  rw [show start+i+2=start+(i+2) by omega,hform,show i+2=i+1+1 by omega,
    Nat.mul_succ, Nat.mul_succ] at hle
  omega

end GreedyDivisibility

namespace GreedyDivisibility

open OMA.S_oeis_a281409

/-- A finite prefix after which every term increases by one. -/
private def Terminal (a : ℕ → ℕ) (i : ℕ) : Prop :=
  1 ≤ i ∧ a (i-1)+1=a i ∧
    (∀ j ≤ i, a j ≤ a i) ∧
    (∀ m ≤ a i, Odd m → ∃ j ≤ i, a j=m) ∧
    ∃ j ≤ i, a j=a i-2

private theorem not_dvd_between {u v : ℕ} (hl : u < v) (hr : v < 2*u) : ¬ u ∣ v := by
  rintro ⟨q,hq⟩
  have hq2 : 2 ≤ q := by
    by_contra h
    interval_cases q <;> simp_all
  have hh := Nat.mul_le_mul_left u hq2
  omega

private theorem terminal_next {a : ℕ → ℕ} {seed i : ℕ}
    (ha : Greedy a seed) (ht : Terminal a i) :
    a (i+1)=a i+1 ∧ Terminal a (i+1) := by
  obtain ⟨hi,hpair,hmax,hodds,j,hji,hj⟩ := ht
  let b := a i
  have hb : a (i-1)+1=b := hpair
  have hnext := ha.2 (i+1) (by omega)
  have hc : Admissible a (i+1) (b+1) := by
    refine ⟨by omega, fun j hj => ?_, fun _ => Or.inr (Or.inl ?_)⟩
    · have hg := hmax j (by omega)
      change a j ≤ b at hg
      omega
    · rw [show i+1-2=i-1 by omega, Nat.add_sub_cancel]
      change b ∣ a (i-1)+(b+1)
      exact ⟨2,by omega⟩
  have he : a (i+1)=b+1 := by
    have hle := hnext.2 hc
    apply le_antisymm hle
    by_contra hbad
    let c := a (i+1)
    have hc0 : 0 < c := hnext.1.1
    have hnew : ∀ j ≤ i, a j ≠ c := fun j hj => hnext.1.2.1 j (by omega)
    have hcb : c ≤ b := by omega
    have hce : Even c := by
      rcases Nat.even_or_odd c with hh | hh
      · exact hh
      · obtain ⟨l,hl,hcl⟩ := hodds c hcb hh
        exact False.elim (hnew l hl hcl)
    have hcb' : c+2 < b := by
      have hn₀ := hnew i le_rfl
      have hn₁ := hnew (i-1) (by omega)
      have hn₂ := hnew j hji
      change b ≠ c at hn₀
      change a j=b-2 at hj
      omega
    obtain ⟨u,hu⟩ := hce
    have htwo : 2 ∣ c := ⟨u,by omega⟩
    have hc2 : 2 ≤ c := by omega
    have heq := hnext.1.2.2 (by omega)
    rw [show i+1-2=i-1 by omega, Nat.add_sub_cancel] at heq
    change DivisibilityTriple (a (i-1)) b c at heq
    rcases heq with h | h | h
    · exact not_dvd_between (by omega) (by omega) h
    · exact not_dvd_between (by omega) (by omega) h
    · have hh := htwo.trans h
      omega
  refine ⟨he, ?_⟩
  have hmax' (j : ℕ) (hj : j ≤ i+1) : a j ≤ b+1 := by
    by_cases h : j ≤ i
    · exact (hmax j h).trans (by omega)
    · rw [show j=i+1 by omega,he]
  refine ⟨by omega, by rw [Nat.add_sub_cancel,he], ?_, ?_, ?_⟩
  · intro j hj
    rw [he]
    exact hmax' j hj
  · intro m hm hodd
    rw [he] at hm
    by_cases h : m ≤ b
    · obtain ⟨j,hj,he'⟩ := hodds m h hodd
      exact ⟨j,by omega,he'⟩
    · exact ⟨i+1,le_rfl,by omega⟩
  · exact ⟨i-1,by omega,by omega⟩

private theorem terminal_tail {a : ℕ → ℕ} {seed i : ℕ}
    (ha : Greedy a seed) (ht : Terminal a i) :
    ∀ j ≥ i, a (j+1)=a j+1 := by
  have hn (t : ℕ) : Terminal a (i+t) := by
    induction t with
    | zero => simpa using ht
    | succ t ih => exact (terminal_next ha ih).2
  intro j hj
  exact (terminal_next ha (show Terminal a j by simpa [Nat.add_sub_of_le hj] using hn (j-i))).1

private theorem unit_formula {a : ℕ → ℕ} {start : ℕ}
    (h : ∀ i ≥ start, a (i+1)=a i+1) (t : ℕ) :
    a (start+t)=a start+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show start+(t+1)=start+t+1 by omega,h _ (by omega),ih]
    omega

private theorem odds_visited {a : ℕ → ℕ} {seed start : ℕ}
    (ha : Greedy a seed) (h : ∀ i ≥ start, a (i+1)=a i+1) :
    ∀ m : ℕ, Odd m → ∃ j, a j=m := by
  intro m hm
  by_contra! hmiss
  obtain ⟨u,hu⟩ := hm
  have hm0 : 0 < m := by omega
  let x := m*(a start+1)+u
  have hx : a start ≤ x := by
    have hp := Nat.mul_le_mul_right (a start+1) (show 1 ≤ m by omega)
    dsimp [x]
    omega
  have hmx : m ≤ x := by
    have hp := Nat.mul_le_mul_left m (show 1 ≤ a start+1 by omega)
    dsimp [x]
    omega
  let t := x-a start
  have hv : a (start+t)=x := by rw [unit_formula h]; dsimp [t]; omega
  have hy : a (start+t+1)=x+1 := by rw [h _ (by omega),hv]
  have hz : a (start+t+2)=x+2 := by
    rw [show start+t+2=start+t+1+1 by omega,h _ (by omega),hy]
  have hAdm : Admissible a (start+t+2) m := by
    refine ⟨hm0, fun j _ => hmiss j, fun _ => Or.inr (Or.inr ?_)⟩
    rw [show start+t+2-2=start+t by omega,show start+t+2-1=start+t+1 by omega,hv,hy]
    exact ⟨2*(a start+1)+1, by dsimp [x]; nlinarith⟩
  have hle := (ha.2 (start+t+2) (by omega)).2 hAdm
  omega

private theorem unit_terminal {a : ℕ → ℕ} {seed start : ℕ}
    (ha : Greedy a seed) (h : ∀ i ≥ start, a (i+1)=a i+1) :
    ∃ i, Terminal a i := by
  let B := (Finset.range start).sup a
  let i := start+B+2
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hf (j : ℕ) (hj : start ≤ j) : a j=a start+(j-start) := by
    conv_lhs => rw [show j=start+(j-start) by omega,unit_formula h]
  have hipos : start ≤ i-1 := by dsimp [i]; omega
  have hi0 : start ≤ i := by dsimp [i]; omega
  have hp : a (i-1)+1=a i := by rw [hf _ hipos,hf _ hi0]; dsimp [i]; omega
  have hb : B ≤ a i := by rw [hf _ hi0]; dsimp [i]; omega
  have hmax (j : ℕ) (hj : j ≤ i) : a j ≤ a i := by
    by_cases h' : j < start
    · exact (Finset.le_sup (f := a) (Finset.mem_range.mpr h')).trans hb
    · rw [hf j (by omega),hf _ hi0]
      omega
  refine ⟨i,hi,hp,hmax,?_,?_⟩
  · intro m hm hodd
    by_cases h' : a start ≤ m
    · refine ⟨start+(m-a start), ?_, ?_⟩
      · rw [hf _ hi0] at hm
        omega
      · rw [unit_formula h]
        omega
    · obtain ⟨j,hj⟩ := odds_visited ha h m hodd
      have hj' : j < start := by
        by_contra hh
        rw [hf j (by omega)] at hj
        omega
      exact ⟨j,by omega,hj⟩
  · refine ⟨i-2,by omega,?_⟩
    have hi2 : start ≤ i-2 := by dsimp [i]; omega
    rw [hf _ hi2,hf _ hi0]
    dsimp [i]
    omega

end GreedyDivisibility

namespace GreedyDivisibility

open OMA.S_oeis_a281409

private def earlierAdmissible (i : ℕ) (old : ∀ j : ℕ, j < i → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ (∀ j (hj : j < i), old j hj ≠ x) ∧
    ∀ h : 2 ≤ i, DivisibilityTriple (old (i-2) (by omega)) (old (i-1) (by omega)) x

private noncomputable def chooseGreedy (seed i : ℕ) : ℕ :=
  if hi : i=0 then seed
  else sInf {x | earlierAdmissible i (fun j _ => chooseGreedy seed j) x}
termination_by i

private theorem choose_rule (seed i : ℕ) (hi : 0 < i) :
    chooseGreedy seed i = sInf {x | Admissible (chooseGreedy seed) i x} := by
  conv_lhs => rw [chooseGreedy, dif_neg (by omega : i ≠ 0)]
  apply congrArg sInf
  ext x
  rfl

private theorem admissible_nonempty (a : ℕ → ℕ) (i : ℕ) (hf : ∀ j < i, 0 < a j) :
    {x | Admissible a i x}.Nonempty := by
  let B := (Finset.range i).sup a
  have hmax (j : ℕ) (hj : j < i) : a j ≤ B :=
    Finset.le_sup (f := a) (Finset.mem_range.mpr hj)
  by_cases h : 2 ≤ i
  · let v := a (i-2)
    let w := a (i-1)
    have hv : 0 < v := hf _ (by omega)
    let x := v*(B+w+1)-w
    have hprod : B+w+1 ≤ v*(B+w+1) := by
      simpa using (Nat.mul_le_mul_right (B+w+1) hv)
    have hx : B < x := by dsimp [x]; omega
    refine ⟨x,by omega,fun j hj => ?_,fun _ => Or.inl ?_⟩
    · have := hmax j hj
      omega
    · change v ∣ w+x
      refine ⟨B+w+1,?_⟩
      dsimp [x]
      omega
  · refine ⟨B+1,by omega,fun j hj => ?_,fun hc => (h hc).elim⟩
    have := hmax j hj
    omega

private theorem greedy_exists (seed : ℕ) (hs : 0 < seed) : ∃ a, Greedy a seed := by
  have h0 : chooseGreedy seed 0 = seed := by rw [chooseGreedy, dif_pos rfl]
  have hpos (i : ℕ) : 0 < chooseGreedy seed i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases he : i=0
      · rw [he,h0]
        exact hs
      have hne := admissible_nonempty (chooseGreedy seed) i ih
      rw [choose_rule seed i (by omega)]
      exact (Nat.sInf_mem hne).1
  refine ⟨chooseGreedy seed,h0,?_⟩
  intro i hi
  have hne := admissible_nonempty (chooseGreedy seed) i (fun j _ => hpos j)
  rw [choose_rule seed i hi]
  exact ⟨Nat.sInf_mem hne,fun _ hx => Nat.sInf_le hx⟩

end GreedyDivisibility

namespace OMA.R_oeis_a281409_R1

open OMA.S_oeis_a281409 GreedyDivisibility

/-- The three unresolved seeds below ten have no terminal prefix. -/
def H1 : Prop :=
  ∀ seed ∈ ({5,7,8} : Finset ℕ), ∀ a, Greedy a seed → ∀ i, ¬ Terminal a i

/-- Seeds ten and above have no terminal prefix. -/
def H2 : Prop :=
  ∀ seed : ℕ, 10 ≤ seed → ∀ a, Greedy a seed → ∀ i, ¬ Terminal a i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281409.main := by
  intro hsmall hlarge seed hseed hallowed
  obtain ⟨a,ha⟩ := GreedyDivisibility.greedy_exists seed hseed
  refine ⟨a,ha,?_⟩
  rintro ⟨s,d,h⟩
  have hd := GreedyDivisibility.eventual_increment_one ha hseed h
  subst d
  obtain ⟨i,hi⟩ := GreedyDivisibility.unit_terminal ha h
  by_cases hlarge' : 10 ≤ seed
  · exact hlarge seed hlarge' a ha i hi
  have hmem : seed ∈ ({5,7,8} : Finset ℕ) := by
    simp at hallowed ⊢
    omega
  exact hsmall seed hmem a ha i hi

end OMA.R_oeis_a281409_R1
