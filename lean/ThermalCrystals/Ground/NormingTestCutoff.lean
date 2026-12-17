import ThermalCrystals.Ground.NormingLocalMultiplier

/-! # A single physical count, field and geometric cutoff for signed test multipliers -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic

variable {n : ℕ} {S : Lattice}

/-- The outer geometry leaves a strict collar, and the field cap starts only
above 9K², beyond the joint 8K² wave threshold. -/
def normingTestCutoff (X Y : Cell) (b K : ℝ) (f : Fin 2 → Rep n) : Rep n :=
  twoHoleSmoothRep n X Y (b/4)*normingFieldGate f (3*K)

def normingTestCutoffFirst (X Y : Cell) (b K : ℝ) {f : Fin 2 → Rep n} (D : ∀ k, FirstDerivatives S (f k)) :
    FirstDerivatives S (normingTestCutoff X Y b K f) :=
  normingProductFirst (twoHoleSmoothFirstDerivatives S n X Y (b/4)) (normingFieldDerivatives f D (3*K))

theorem normingTestCutoff_range (X Y : Cell) (b K : ℝ) (f : Fin 2 → Rep n) (q : SectorConfig n) :
    0≤normingTestCutoff X Y b K f q ∧ normingTestCutoff X Y b K f q≤1 := by
  let p : ColumnIndex' n := (0,0,0,q)
  exact ⟨mul_nonneg (twoHoleSmooth_nonneg X Y (b/4) n p) (normingFieldGate_range f (3*K) q).1,
    (mul_le_of_le_one_left (normingFieldGate_range f (3*K) q).1 (twoHoleSmooth_le_one X Y (b/4) n p)).trans
      (normingFieldGate_range f (3*K) q).2⟩

theorem normingTestCutoff_active {X Y : Cell} {b K : ℝ} (hb : 0<b) (hK : 0<K) (f : Fin 2 → Rep n)
    (p : ColumnIndex' n) (nz : normingTestCutoff X Y b K f p.2.2.2≠0) :
    twoHoleSymbol X Y (b/4) n p=1 ∧ normingJointSquare f p.2.2.2<18*K^2 := by
  change twoHoleSmooth X Y (b/4) n p*upperCountGate ((3*K)^2) (normingJointSquare f p.2.2.2)≠0 at nz
  refine ⟨(twoHoleSymbol_mem ..).resolve_left (fun h => nz ?_),lt_of_not_ge fun h => nz ?_⟩
  · rw [twoHoleSmooth_eq_zero (by positivity) h,zero_mul]
  · rw [upperCountGate_zero (by positivity) (by nlinarith only [h]),mul_zero]

theorem normingTestCutoff_symm (X Y : Cell) (b K : ℝ) {f : Fin 2 → Rep n}
    (sym : ∀ k (π : Equiv.Perm (Fin n)) q, f k (q ∘ π)=f k q) (π : Equiv.Perm (Fin n)) (q : SectorConfig n) :
    normingTestCutoff X Y b K f (q ∘ π)=normingTestCutoff X Y b K f q := by
  change twoHoleSmoothRep n X Y (b/4) (q ∘ π)*upperCountGate _ (∑ k, (f k (q ∘ π))^2)=_
  rw [twoHoleSmoothRep_perm]
  simp only [sym]
  rfl

/-- The cutoff's entire spectator gradient is bounded uniformly before all cell
sizes, all K≥1, and all signed field tuples satisfying the common physical gradient bound. -/
theorem normingTestCutoff_cost (Λ : Lattice) {a P : ℝ} (ha : 0<a) (hP : 0≤P) :
    ∃ B ≥ (0:ℝ), ∀ l (hl : 1≤l) (n : ℕ) (X Y : Cell) (f : Fin 2 → Rep n),
    ∀ (F : ∀ k, FirstDerivatives (Λ.supercell l hl) (f k)) {K : ℝ}, 1≤K →
    (∀ q, (∑ p : Fin n × Fin 3, ∑ k, ((F k).d p.1 p.2 q)^2)≤P*f 0 q) → ∀ q,
    (∑ i, ∑ j, ((normingTestCutoffFirst X Y (a/(l:ℝ)) K F).d i j q)^2)≤B := by
  obtain ⟨G,hG,geo⟩ := twoHoleSmoothFirstDerivatives_bound
  obtain ⟨V,hV,field⟩ := normingFieldGate_cost
  let A := G*‖toCoordCLM Λ‖^2/(a/4)^2
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨2*(1^2*A+V*P),by positivity,?_⟩
  intro l hl n X Y f F K hK source q
  have lp : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  let b := a/(l:ℝ)
  let h := twoHoleSmoothRep n X Y (b/4)
  have hb : 0<b := div_pos ha lp
  apply normingProductFirst_bound (twoHoleSmoothFirstDerivatives (Λ.supercell l hl) n X Y (b/4))
    (normingFieldDerivatives f F (3*K)) (fun z => ⟨twoHoleSmooth_nonneg X Y (b/4) n (0,0,0,z),
      twoHoleSmooth_le_one X Y (b/4) n (0,0,0,z)⟩) (mul_nonneg hV hP) hA _ _ q
  · intro z
    have h := geo Λ l hl n X Y (b/4) (by positivity) z
    have eq : (l:ℝ)*(b/4)=a/4 := by dsimp [b]; field_simp
    rwa [eq] at h
  · intro z _
    refine ⟨by rw [abs_of_nonneg (normingFieldGate_range f (3*K) z).1]; exact (normingFieldGate_range ..).2,?_⟩
    have h := field f F 0 hP (by linarith : 0<3*K) z (source z)
    rw [Fintype.sum_prod_type] at h
    exact h.trans (div_le_self (mul_nonneg hV hP) (by linarith))

namespace PhysicalNormingTest
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
  {hN : M.q*l^3=n+2} {X Y : Cell} {δ C b K τ ε U : ℝ}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {Q : Γ.NormingExteriorForm hN gr X Y δ C} {f : Fin 2 → Rep n} {v w : ColumnSpace' (Λ.supercell l hl) n}

end PhysicalNormingTest
end ThermalCrystals.Ground
