import OMAReductions.R_oeis_a117339_R2_H2_R1

open OMA.S_oeis_a117339

private def smallValue (s : ℕ) : ℕ :=
  (171592894479808674026740276144245871649013636739842709589157921920386403141928028825362307250174031632293829869905773704782103357860043341018427693822009807344794278711634736501522643273406501711136877149655187671780375174747226508305771673486670059289320993294734148982582096451623010788888193002582979543546683050443931150064061045186148026106279201059192267180568604076534682170629886889455324789074837258929833845401838467636065149621870597659941413644420224940236397105202758835855622843874351866859664196195311693459209346437149814842961987490906504578654908948894358366700363199376621715740795249242357191662574670140680460089444266062890219410736010327120108470213999457192476394148288367192782370822389233809939118423400148760279566520815769027916324938372541978085649054430981246791331565960465850533227583277758052497586365658520539040665355359473504762529114986242166059074989359252512058903808978107845738675621918735417193112638823448171131279940785798415732161945416576886477647512064 >>> (9 * s)) % 512

private def value (s : ℕ) : ℕ :=
  if s < 369 then smallValue s else reduceSum s

private lemma value_eq (s : ℕ) : value s = reduceSum s := by
  have table : ∀ i : Fin 369, smallValue i.val = reduceSum i.val := by decide +kernel
  by_cases hs : s < 369
  · exact (if_pos hs).trans (table ⟨s, hs⟩)
  · exact if_neg hs

private def advance : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | n + 1, p => advance n (p.2, value (p.1 + p.2))

private lemma advance_from (a b i n : ℕ) :
    advance n (term a b i, term a b (i+1)) =
      (term a b (i+n), term a b (i+n+1)) := by
  induction n generalizing i with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance, value_eq]
    change advance n (term a b (i+1), term a b (i+2)) = _
    have add : (i+1)+n = i+(n+1) := by omega
    simpa only [add, Nat.succ_eq_add_one] using ih (i+1)

private lemma after_return (a b s d : ℕ)
    (h : advance (s+d) (a,b) = advance s (a,b)) :
    ∀ n ≥ s, term a b (n+d) = term a b n := by
  change advance (s+d) (term a b 0, term a b (0+1)) =
    advance s (term a b 0, term a b (0+1)) at h
  rw [advance_from, advance_from] at h
  simp only [Nat.zero_add, Prod.mk.injEq] at h
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  calc
    term a b (s+k+d) = term a b ((s+d)+k) := by rw [show s + k + d = s + d + k by omega]
    _ = term (term a b (s+d)) (term a b (s+d+1)) k :=
      (OMA.R_oeis_a117339_R2.shift a b (s+d) k).symm
    _ = term (term a b s) (term a b (s+1)) k := by rw [h.1, h.2]
    _ = term a b (s+k) := OMA.R_oeis_a117339_R2.shift a b s k

private def Returns (a : ℕ) : Prop :=
  ∀ b : Fin 64, 0 < a → 0 < b.val → a + b.val < 64 →
    advance 46 (a,b.val) = advance 40 (a,b.val)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma rows0 : ∀ i : Fin 8, Returns (0+i.val) := by
  unfold Returns
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma rows1 : ∀ i : Fin 8, Returns (8+i.val) := by
  unfold Returns
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma rows2 : ∀ i : Fin 8, Returns (16+i.val) := by
  unfold Returns
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma rows3 : ∀ i : Fin 8, Returns (24+i.val) := by
  unfold Returns
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma rows4 : ∀ i : Fin 8, Returns (32+i.val) := by
  unfold Returns
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma rows5 : ∀ i : Fin 8, Returns (40+i.val) := by
  unfold Returns
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma rows6 : ∀ i : Fin 8, Returns (48+i.val) := by
  unfold Returns
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma rows7 : ∀ i : Fin 8, Returns (56+i.val) := by
  unfold Returns
  decide +kernel

private lemma finite_returns (a : Fin 64) : Returns a.val := by
  let i : Fin 8 := ⟨a.val % 8, Nat.mod_lt _ (by decide)⟩
  have e : a.val = 8 * (a.val / 8) + i.val := by dsimp [i]; omega
  have hi : a.val / 8 ≤ 7 := by omega
  generalize h : a.val / 8 = q at e hi
  interval_cases q
  · rw [e]
    exact rows0 i
  · rw [e]
    exact rows1 i
  · rw [e]
    exact rows2 i
  · rw [e]
    exact rows3 i
  · rw [e]
    exact rows4 i
  · rw [e]
    exact rows5 i
  · rw [e]
    exact rows6 i
  · rw [e]
    exact rows7 i

theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R1.H2 := by
  intro a b ha hb _ hsum
  exact ⟨40, 6, by decide, after_return a b 40 6
    (finite_returns ⟨a, by omega⟩ ⟨b, by omega⟩ ha hb hsum)⟩
