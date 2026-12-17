import ThermalCrystals.GibbsLimitDensityReadouts

/-! Large-supercell estimates suffice along each specified Gibbs measure limit.
The physical distribution can be used directly before any Fejér regularization. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary

/-- The exterior comparisons need only hold after the fixed charts fit in the
supercell. The point, mollifier scale and transfer window of each floor test
are held fixed when taking the volume limit. -/
theorem gibbsWardPassage_of_eventual_signed_and_spectator (L : Lattice) (M : NeutralMotif L)
    {β : ℝ} (hβ : 0 < β) (spectator : EventualSpectatorReadouts L M β)
    (physical : ∀ G : Cell → ℝ, IsPeriodicGreen L G → MemLp G 2 μcell → ∃ U K : ℝ,
      ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
        (∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) ∧
        ∃ R : Cell → ℝ, MemLp R 3 μcell ∧ eLpNorm R 3 μcell ≤ ENNReal.ofReal K ∧
          IsLaplacian L B.primitiveDensity
            (fun x => R x - 4*nuclear L M G x*B.primitiveDensity x)) :
    GibbsWardPassage L M β := by
  intro ν _ limit G hG h₂
  obtain ⟨U,K,est⟩ := physical G hG h₂
  obtain ⟨d,g,rep,bounds,mass,lap,hg,hR,_⟩ := gibbs_signed_density_limit_eventually L M β
    limit (nuclear L M G) (nuclear_l2 L M h₂) (m:=0) (U:=U) (K:=K) le_rfl
    (est.mono fun l h hl B => ⟨(h hl B).1.mono (fun x hx => ⟨ENNReal.toReal_nonneg,hx⟩),
      (h hl B).2⟩)
  obtain ⟨η,hη,p₀,A,B,D,r₀,hp,hA,hB,hD,hr₀,readout⟩ := spectator
  obtain ⟨l,hl,state,inc,weak⟩ := limit
  have freq (x) (r : ℝ) (hr : r ∈ Ioo 0 r₀) (R : ℝ) (hR : 1 ≤ R) :=
    ((inc.tendsto_atTop.eventually (readout x r hr R hR)).mono
      (fun j hj => hj (hl j) (state j))).frequently
  have lower := spectator_floor_of_weak_readouts L hη weak (fun x => (bounds x).1)
    rep hβ hp hA hB hD hr₀ freq
  exact ⟨⟨d, rep, ⟨_,lower.1,lower.2⟩, mass, g, lap, hg, hR⟩⟩

end ThermalCrystals.PhysicalBoundary
