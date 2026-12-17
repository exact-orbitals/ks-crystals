import ThermalCrystals.GibbsRadialTestedExterior
import ThermalCrystals.GibbsRadialCountGate

/-! # Canonical spin-sector membership of the actual postselected Gibbs ensemble -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

theorem GibbsCell.radialGatedKet_member (B : GibbsCell M β l hl)
    (g : SectorConfig (M.q*l^3) → ℝ) (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ) = g x) (n : ℕ) :
    B.radialGatedKet g hm hg n ∈ B.trace.space (Λ.supercell l hl) := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let f := B.ψ n
  let v := B.radialGatedKet g hm hg n
  have coeff : ⇑v =ᵐ[μ] fun x => (g x:ℂ)*f x := MemLp.coeFn_toLp _
  have alt (hf : f ∈ FermionSpace S N) : v ∈ FermionSpace S N := by
    apply (mem_fermionSpace _).2
    intro σ
    let k : ℂ := (Equiv.Perm.sign σ : ℤ)
    have mp : MeasurePreserving (fun x : SectorConfig N => x ∘ σ) μ μ :=
      measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
        σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
    have hf' := fermionPerm_apply_ae σ f
    rw [(mem_fermionSpace _).1 hf σ] at hf'
    apply Lp.ext
    filter_upwards [fermionPerm_apply_ae σ v, mp.quasiMeasurePreserving.ae coeff, coeff,
      Lp.coeFn_smul k v,hf',Lp.coeFn_smul k f] with x hv hvg hvx hsv hfl hs
    change (fermionPerm S σ v) x = (k • v) x
    change (k • v) x = k * v x at hsv
    change (k • f) x = k * f x at hs
    rw [hv,hvg,symm,hsv,hvx,← hfl,hs]
    change (g x:ℂ)*(k*f x) = k*((g x:ℂ)*f x)
    ring
  have orig : f ∈ B.trace.space S := B.member n
  change v ∈ B.trace.space S
  cases he : B.trace with
  | full =>
    rw [he] at orig
    exact alt orig
  | fixed up =>
    rw [he] at orig
    obtain ⟨hf,hoff⟩ := (mem_spinSector f _).1 orig
    refine (mem_spinSector v _).2 ⟨alt hf,?_⟩
    filter_upwards [coeff,hoff] with x hx hspin
    intro hout
    rw [hx,hspin hout,mul_zero]

end ThermalCrystals.PhysicalBoundary
