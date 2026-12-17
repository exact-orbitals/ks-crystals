import ThermalCrystals.Ground.GenericAngularTensorIntegrals

/-! # The ambient forcing column on the physical two-tag chart -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "P" => Phys × Phys
local notation "volP" => (volume : Measure P)

/-- Reassemble the pole, mass, frozen shift, radial drift and spectator
commutator into one L² column before choosing the transverse form test. -/
theorem physical_ambient_source_pair {f p m d k w : P → H} (C : ℝ)
    (hf : MemLp f 2 volP) (hp : MemLp p 2 volP) (hm : MemLp m 2 volP)
    (hd : MemLp d 2 volP) (hk : MemLp k 2 volP) (hw : MemLp w 2 volP) :
    let a := fun z => p z+m z+C • f z-d z+k z
    MemLp a 2 volP ∧ Integrable (fun z => (⟪w z,a z⟫_ℂ).re) volP ∧
      (∫ z, (⟪w z,a z⟫_ℂ).re) =
        (∫ z, ⟪w z,p z⟫_ℂ).re+(∫ z, ⟪w z,m z⟫_ℂ).re+C*(∫ z,(⟪f z,w z⟫_ℂ).re)-
          (∫ z, ⟪w z,d z⟫_ℂ).re+(∫ z, ⟪w z,k z⟫_ℂ).re := by
  intro a
  have ha : MemLp a 2 volP := (((hp.add hm).add (hf.const_smul C)).sub hd).add hk
  have ip := jointPair_integrable hw hp
  have im := jointPair_integrable hw hm
  have id' := jointPair_integrable hw hd
  have ik := jointPair_integrable hw hk
  have iF := jointPair_integrable hw hf
  have complexEq (z : P) : ⟪w z,a z⟫_ℂ = ⟪w z,p z⟫_ℂ+⟪w z,m z⟫_ℂ+
      (C:ℂ)*⟪w z,f z⟫_ℂ-⟪w z,d z⟫_ℂ+⟪w z,k z⟫_ℂ := by
    simp only [a,inner_add_right,inner_sub_right,←Complex.coe_smul,inner_smul_right]
  refine ⟨ha,(jointPair_integrable hw ha).re,?_⟩
  have reI {u : P → ℂ} (hu : Integrable u volP) : (∫ z, (u z).re)=(∫ z, u z).re := integral_re hu
  rw [reI (jointPair_integrable hw ha)]
  simp_rw [complexEq]
  have ic : Integrable (fun z => (C:ℂ)*⟪w z,f z⟫_ℂ) volP := iF.const_mul _
  have is₂ : Integrable (fun z => ⟪w z,p z⟫_ℂ+⟪w z,m z⟫_ℂ) volP := ip.add im
  have is₃ : Integrable (fun z => ⟪w z,p z⟫_ℂ+⟪w z,m z⟫_ℂ+(C:ℂ)*⟪w z,f z⟫_ℂ) volP := is₂.add ic
  have is₄ : Integrable (fun z => ⟪w z,p z⟫_ℂ+⟪w z,m z⟫_ℂ+(C:ℂ)*⟪w z,f z⟫_ℂ-⟪w z,d z⟫_ℂ) volP := is₃.sub id'
  rw [integral_add is₄ ik,integral_sub is₃ id',integral_add is₂ ic,integral_add ip im,integral_const_mul]
  simp only [Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul]
  have switched : (∫ z, ⟪w z,f z⟫_ℂ).re=(∫ z, (⟪f z,w z⟫_ℂ).re) :=
    (reI iF).symm.trans (integral_congr_ae (.of_forall fun z => inner_re_symm (𝕜:=ℂ) (w z) (f z)))
  rw [switched]

end ThermalCrystals.Ground.ColumnEngine
