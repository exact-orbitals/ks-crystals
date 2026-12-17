import ThermalCrystals.Ground.ShellSelection
import ThermalCrystals.SharedCountConfigurationGate

/-! Physical jets of a family divided by its positive pointwise Euclidean norm. -/
noncomputable section
open Finset
namespace ThermalCrystals.Ground.ShellSelection
open GateKinetic RadialCountGate

variable {S : Lattice} {n : ℕ} {ι : Type*} [Fintype ι]

private def squares (T : ι → Rep n) : Rep n := ∑ k, T k * T k

private theorem squares_apply (T : ι → Rep n) (q : SectorConfig n) :
    squares T q = ∑ k, (T k q)^2 := by
  simp only [squares, ContinuousMap.sum_apply, ContinuousMap.mul_apply, sq]

private def squaresJet (T : ι → Rep n) (D : ∀ k, Derivatives S (T k)) :
    Derivatives S (squares T) where
  d i a := ∑ k, (productJet (D k) (D k)).d i a
  dd i a := ∑ k, (productJet (D k) (D k)).dd i a
  first i a q t := by
    let X := fun r => sectorDisplace S (sectorAxis i a r) q
    change HasDerivAt (fun r => squares T (X r)) ((∑ k, (productJet (D k) (D k)).d i a) (X t)) t
    simp only [squares, ContinuousMap.sum_apply]
    apply HasDerivAt.fun_sum
    intro k _
    exact (productJet (D k) (D k)).first i a q t
  second i a q t := by
    let X := fun r => sectorDisplace S (sectorAxis i a r) q
    change HasDerivAt (fun r => (∑ k, (productJet (D k) (D k)).d i a) (X r))
      ((∑ k, (productJet (D k) (D k)).dd i a) (X t)) t
    simp only [ContinuousMap.sum_apply]
    apply HasDerivAt.fun_sum
    intro k _
    exact (productJet (D k) (D k)).second i a q t

private def invRoot (g : Rep n) (p : ∀ q, 0 < g q) : Rep n :=
  ⟨fun q => (Real.sqrt (g q))⁻¹, (Real.continuous_sqrt.comp g.continuous).inv₀
    fun q => (Real.sqrt_pos.mpr (p q)).ne'⟩

private def invRootD (g : Rep n) (p : ∀ q, 0 < g q) (v : Rep n) : Rep n :=
  (-(1/2) : ℝ) • (invRoot g p ^ 3 * v)

private theorem invRoot_along (g : Rep n) (p : ∀ q, 0 < g q) (i : Fin n) (a : Fin 3)
    (v : Rep n) (d : WardPilot.Along S i a g v) :
    WardPilot.Along S i a (invRoot g p) (invRootD g p v) := by
  intro q t
  let X := fun r => sectorDisplace S (sectorAxis i a r) q
  have h : HasDerivAt (fun r => g (X r)) (v (X t)) t := d q t
  have hp := Real.sqrt_pos.mpr (p (X t))
  have h₁ := (h.sqrt (p (X t)).ne').inv hp.ne'
  apply h₁.congr_deriv
  change -(v (X t) / (2 * Real.sqrt (g (X t)))) / Real.sqrt (g (X t)) ^ 2 =
    -(1/2) * ((Real.sqrt (g (X t)))⁻¹ ^ 3 * v (X t))
  field_simp

private def invRootJet (g : Rep n) (D : Derivatives S g) (p : ∀ q, 0 < g q) :
    Derivatives S (invRoot g p) where
  d i a := invRootD g p (D.d i a)
  dd i a := (-(1/2) : ℝ) •
    ((3 : ℝ) • (invRoot g p ^ 2 * invRootD g p (D.d i a)) * D.d i a +
      invRoot g p ^ 3 * D.dd i a)
  first i a := invRoot_along g p i a _ (D.first i a)
  second i a q t := by
    let X := fun r => sectorDisplace S (sectorAxis i a r) q
    have h : HasDerivAt (fun r => invRoot g p (X r)) (invRootD g p (D.d i a) (X t)) t :=
      invRoot_along g p i a _ (D.first i a) q t
    have hv : HasDerivAt (fun r => (D.d i a) (X r)) ((D.dd i a) (X t)) t := D.second i a q t
    have h₁ := (((h.pow 3).mul hv).const_mul (-(1/2) : ℝ))
    apply h₁.congr_deriv
    change _ = -(1/2) * ((3*((invRoot g p (X t))^2 * invRootD g p (D.d i a) (X t))) *
        (D.d i a) (X t) + (invRoot g p (X t))^3 * (D.dd i a) (X t))
    norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    ring

/-- Normalize all gates jointly over the finite label set. Positivity at every configuration
keeps the inverse square root smooth along all physical sector translations. -/
def normalizedGate (T : ι → Rep n) (p : ∀ q, 0 < ∑ k, (T k q)^2) (k : ι) : Rep n :=
  T k * invRoot (squares T) (fun q => (squares_apply T q).symm ▸ p q)

def normalizedGateJet (T : ι → Rep n) (D : ∀ k, Derivatives S (T k))
    (p : ∀ q, 0 < ∑ k, (T k q)^2) (k : ι) : Derivatives S (normalizedGate T p k) :=
  productJet (D k) (invRootJet (squares T) (squaresJet T D) _)

theorem normalizedGate_apply (T : ι → Rep n) (p : ∀ q, 0 < ∑ k, (T k q)^2) (k : ι)
    (q : SectorConfig n) : normalizedGate T p k q = normalized (fun b => T b q) k := by
  change T k q * (Real.sqrt (squares T q))⁻¹ = T k q / _
  rw [squares_apply, div_eq_mul_inv]

theorem normalizedGateJet_d (T : ι → Rep n) (D : ∀ k, Derivatives S (T k))
    (p : ∀ q, 0 < ∑ k, (T k q)^2) (k : ι) (i : Fin n) (a : Fin 3) (q : SectorConfig n) :
    (normalizedGateJet T D p k).d i a q =
      normalizedD (fun b => T b q) (fun b => (D b).d i a q) k := by
  have hsum : ((squaresJet T D).d i a) q = 2 * ∑ b, T b q * (D b).d i a q := by
    simp only [squaresJet, ContinuousMap.sum_apply, productJet, ContinuousMap.add_apply,
      ContinuousMap.mul_apply, Finset.mul_sum]
    exact sum_congr rfl fun b _ => by ring
  change (D k).d i a q * (Real.sqrt (squares T q))⁻¹ +
    T k q * (-(1/2) * ((Real.sqrt (squares T q))⁻¹ ^ 3 * ((squaresJet T D).d i a) q)) = _
  rw [squares_apply, hsum]
  unfold normalizedD
  let s := ∑ b, T b q ^ 2
  let z := ∑ b, T b q * (D b).d i a q
  change _ = ((D k).d i a q - T k q * z / s) / Real.sqrt s
  have h : 0 < s := p q
  have hs := Real.sq_sqrt h.le
  have hr := (Real.sqrt_pos.mpr h).ne'
  change (D k).d i a q * (Real.sqrt s)⁻¹ + T k q * (-(1/2) * ((Real.sqrt s)⁻¹ ^ 3 * (2*z))) = _
  have algebra (x dx z r s : ℝ) (hr : r ≠ 0) (e : r^2 = s) :
      dx * r⁻¹ + x * (-(1/2) * (r⁻¹ ^ 3 * (2*z))) = (dx - x*z/s)/r := by
    subst s
    field_simp
    ring
  exact algebra _ _ _ _ _ hr hs

end ThermalCrystals.Ground.ShellSelection
