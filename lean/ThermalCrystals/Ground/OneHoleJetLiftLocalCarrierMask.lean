import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierSymbol
import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierTaylor

/-! # Identify the two carrier columns on the masked physical graph

Apply the signed coefficient to the gated word before projecting. The
transverse part of the tested graph is then fixed by its value and
injectivity. No inverse bound on evaluation is required.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
open private signed_gate_commute from ThermalCrystals.Ground.OneHoleJetLiftSignedSource
attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Pointwise closing step of the masked source, with the gate and the increment
abstract. Kept apart so that its rewrites do not meet the physical instances. -/
private theorem mask_point {S : Lattice} {n : ℕ} (I : F →L[ℝ] ColumnSpace S n)
    (K L : ColumnSpace S n →L[ℝ] ColumnSpace S n) (c : ℝ) (y w : ColumnSpace S n) (bx g : F)
    (v : I bx = c • K y) (force : K w = -L (K y)) (ag : g = I.adjoint (-L (I bx))) :
    I.adjoint (c • K w) = g := by
  rw [ag,v,force,L.map_smul,smul_neg]

theorem oneHole_carrier_mask_source {S : Lattice} {n : ℕ} (I : F →L[ℝ] ColumnSpace S n)
    (inj : Function.Injective I) (z : Cell) (a : ℝ) (W : Rep n) (m : ℕ)
    (β : Phys → Rep n) (G : Phys → F →L[ℝ] F) (U : Set Phys)
    (agree : ∀ x ∈ U, ∀ b : F, I b ∈ Set.range (oneHoleLiftGateMap S z a W m) →
      G x b = I.adjoint (-columnMult S (β x) (I b)))
    (φ : Cutoff 3) (sub : tsupport (⇑φ) ⊆ U) (t : ℝ) (u A : Column 3 (ColumnSpace S n))
    (act : ∀ᵐ x ∂volume, x ∈ U → A x = (t:ℂ) • u x - columnMult S (β x) (u x)) :
    let K := (oneHoleLiftGateMap S z a W m).restrictScalars ℝ
    ∀ b : Column 3 F, I.compLpL 2 volume b = tagMaskedColumn φ K u →
      ∀ᵐ x ∂volume, I.adjoint (tagMaskedColumn φ K (A - t • u) x) = G x (b x) := by
  intro K b hb
  have val : ∀ᵐ x ∂volume, I (b x) = φ x • K (u x) := by
    have h := I.coeFn_compLpL b
    rw [hb] at h
    exact h.symm.trans (tagMaskedColumn_ae φ K u)
  filter_upwards [tagMaskedColumn_ae φ K (A - t • u),Lp.coeFn_sub A (t • u),
    Lp.coeFn_smul t u,act,val] with x e d p law v
  rw [e]
  by_cases hx : x ∈ U
  · have range : I (b x) ∈ Set.range (oneHoleLiftGateMap S z a W m) := by
      refine ⟨φ x • u x,?_⟩
      change K (φ x • u x) = _
      rw [map_smul,v]
    have signed : K (A x) = (t:ℂ) • K (u x) - columnMult S (β x) (K (u x)) := by
      rw [law hx]
      exact signed_gate_commute S n z a (oneHoleLiftPower (oneHoleSmoothRep z a n) W m)
        (β x) t (u x)
    let L := (gateCLM S n (β x)).restrictScalars ℝ
    have mult (y) : columnMult S (β x) y = L y := (gateCLM_apply (β x) y).symm
    have force : K ((A - t • u : Column 3 (ColumnSpace S n)) x) = -L (K (u x)) := by
      rw [d,Pi.sub_apply,p,Pi.smul_apply,map_sub,map_smul,signed,Complex.coe_smul,mult]
      -- The two copies of `t • K (u x)` may carry different real-module instances,
      -- so cancel them by `sub_sub_cancel_left` instead of rewriting with `sub_self`.
      exact sub_sub_cancel_left _ _
    have ag := agree x hx (b x) range
    rw [mult] at ag
    exact mask_point I K L (φ x) (u x) _ (b x) _ v force ag
  · have zero : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (sub h))
    rw [zero] at v
    have v₀ : I (b x) = 0 := v.trans (zero_smul _ _)
    rw [zero]
    refine ((congrArg I.adjoint (zero_smul _ _)).trans (map_zero _)).trans ?_
    rw [inj (v₀.trans (map_zero I).symm),map_zero]

theorem oneHole_carrier_mask_transverse {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (I : F →L[ℝ] H) (inj : Function.Injective I)
    (k : ℕ) (v : energyGraph 3 I) (b : Column 3 F) (u : Column 3 H)
    (rep : I.compLpL 2 volume b = u) (val : energyValue I v = angularTail k u) :
    energyTransverse I v = angularTail k b := by
  have eq : I.compLpL 2 volume (energyTransverse I v) =
      I.compLpL 2 volume (angularTail k b) := by
    rw [← oneHole_tail_real_map,rep]
    exact val
  apply Lp.ext
  have h := I.coeFn_compLpL (energyTransverse I v)
  rw [eq] at h
  filter_upwards [h,I.coeFn_compLpL (angularTail k b)] with x a c using inj (a.symm.trans c)

end ThermalCrystals.Ground
