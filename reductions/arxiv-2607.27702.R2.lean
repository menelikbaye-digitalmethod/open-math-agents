import OMAStatements.S_arxiv_2607_27702

-- Credit: @JohannesDav
namespace OMA.R_arxiv_2607_27702_R2
open PowerSeries OMA.S_arxiv_2607_27702

private theorem integral_iff_range (f : PowerSeries ℚ) :
    (∀ n : ℕ, ∃ z : ℤ, coeff n f = (z : ℚ)) ↔ f ∈ (PowerSeries.map (Int.castRingHom ℚ)).range := by
  classical
  constructor
  · intro h
    choose z hz using h
    refine ⟨PowerSeries.mk z,?_⟩
    ext n
    simpa using (hz n).symm
  · rintro ⟨g,rfl⟩ n
    exact ⟨coeff n g, by simp⟩

private theorem integral_variable (m : ℕ) :
    macMahonVariable m ∈ (PowerSeries.map (Int.castRingHom ℚ)).range := by
  apply (integral_iff_range _).mp
  intro n
  refine ⟨((if m ∣ n then n/m else 0 : ℕ) : ℤ),?_⟩
  simp only [macMahonVariable,coeff_mk]
  split_ifs <;> simp only [Int.cast_natCast, Nat.cast_zero,Int.cast_zero]

private theorem integral_mac (k : ℕ) :
    macMahon k ∈ (PowerSeries.map (Int.castRingHom ℚ)).range := by
  apply (integral_iff_range _).mp
  intro n
  let I := (PowerSeries.map (Int.castRingHom ℚ)).range
  have h : (∑ s ∈ (Finset.Icc 1 n).powersetCard k, ∏ m ∈ s, macMahonVariable m) ∈ I :=
    I.sum_mem (fun s _ => I.prod_mem (fun m _ => integral_variable m))
  simpa only [macMahon,coeff_mk] using (integral_iff_range _).mpr h n

/-- The integral divided congruences between classical level-one modular forms lie in the
MacMahon ring. The normalized Tate parameter algebra gives a geometric approach to this step. -/
def H1 : Prop :=
  ∀ f : PowerSeries ℚ, f ∈ Algebra.adjoin ℚ {eisenstein 3 240,eisenstein 5 (-504)} →
    (∀ n : ℕ, ∃ z : ℤ, coeff n f = (z:ℚ)) →
    f ∈ Subring.closure (Set.range fun r : ℕ => macMahon (r+1))

/-- Every rational quasimodular form is a rational classical modular combination plus an
integral MacMahon polynomial. Both summands have unrestricted mixed weight. -/
def H2 : Prop :=
  ∀ f : PowerSeries ℚ,
    f ∈ Algebra.adjoin ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} ↔
      ∃ y ∈ Algebra.adjoin ℚ {eisenstein 3 240,eisenstein 5 (-504)},
      ∃ g ∈ Subring.closure (Set.range fun r : ℕ => macMahon (r+1)), f = y+g

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_27702.main := by
  intro classicalSector decomposition f
  let G := Subring.closure (Set.range fun r : ℕ => macMahon (r+1))
  let I := (PowerSeries.map (Int.castRingHom ℚ)).range
  have hGI : G ≤ I := Subring.closure_le.mpr (by rintro _ ⟨r,rfl⟩; exact integral_mac _)
  constructor
  · intro hg
    exact ⟨(decomposition f).mpr ⟨0,zero_mem _,f,hg,by simp⟩,(integral_iff_range _).mpr (hGI hg)⟩
  · rintro ⟨hQ,hi⟩
    obtain ⟨y,hy,g,hg,rfl⟩ := (decomposition f).mp hQ
    have hyI : y ∈ I := by
      simpa using I.sub_mem ((integral_iff_range _).mp hi) (hGI hg)
    exact G.add_mem (classicalSector y hy ((integral_iff_range _).mpr hyI)) hg

end OMA.R_arxiv_2607_27702_R2
