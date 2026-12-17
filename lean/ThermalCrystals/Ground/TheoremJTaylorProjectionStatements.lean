import ThermalCrystals.Ground.AngularProjection

/-!
# Theorem J (R-inst): the Taylor projection leaf (statements only)

In (R-inst) the multiplier sources of the instance equation (the `B` multiplier at the centre and the
field multiplier at the receiver) are Taylor expanded in the tag variable, and each Taylor term is a
homogeneous polynomial `P_j` of degree `j` times the chart column. Its degree-`d` angular coefficient
couples only finitely many degrees `e` of the column, with the Gaunt selection rule
`d ≤ j + e`, `e ≤ j + d` and `j + d + e` even.

* `taylorProjection_product_statement`: for `P` homogeneous of degree `j`, `r > 0` and any `F`
  whose restriction to the sphere of radius `r` is integrable,
  `angCoeff k (P • F) r = r^j • Σ_{e ≤ j + k.1} Σ_i ⟨Y_k P, Y_{e,i}⟩_{S²} • angCoeff ⟨e,i⟩ F r`.
  (Proof sketch: `P(rω) = r^j P(ω)`; `Y_k P` is a polynomial of degree `≤ j + k.1`, so its sphere
  restriction lies in `polyL2 (j + k.1) = harmUpTo (j + k.1)` (`harmUpTo_eq_polyL2`) and equals its
  finite harmonic expansion almost everywhere on `S²`.)
* `taylorProjection_selection_statement`: the coupling `∫_{S²} Y_{d,i} P Y_{e,i'} dσ` vanishes when
  `j + e < d`, when `j + d < e`, or when `j + d + e` is odd. (Proof sketch: the first two from
  `harmUpTo_isOrtho`, applied to `P Y_{e,i'}` or `P Y_{d,i}`; parity from the antipodal map, which
  preserves `sphMeasure`, and `peval_smul` with `c = -1`.)

Both are generic facts about spherical harmonics, independent of the lattice setting.
-/

noncomputable section

open MeasureTheory Metric

namespace ThermalCrystals.Ground

/-- **Taylor projection, product formula.** The degree-`k` angular coefficient of a homogeneous
degree-`j` polynomial times `F` is `r^j` times a finite combination of the angular coefficients of
`F` of degree `e ≤ j + k.1`, with the sphere couplings `∫ Y_k P Y_{e,i}` as coefficients. -/
def taylorProjection_product_statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : ℕ) (P : Poly3), P.IsHomogeneous j →
    ∀ (F : Phys → H) (k : SphIdx) (r : ℝ), 0 < r →
      Integrable (fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys))) sphMeasure →
      angCoeff k (fun x => peval P x • F x) r =
        r ^ j • ∑ e ∈ Finset.range (j + k.1 + 1), ∑ i : Fin (2 * e + 1),
          (∫ ω, Yk k ω * peval P ω * Yk ⟨e, i⟩ ω ∂sphMeasure) • angCoeff ⟨e, i⟩ F r

/-- **Taylor projection, selection rule.** The sphere coupling of a homogeneous degree-`j`
polynomial between degrees `d` and `e` vanishes unless `|d - e| ≤ j` and `j + d + e` is even. -/
def taylorProjection_selection_statement : Prop :=
  ∀ (j : ℕ) (P : Poly3), P.IsHomogeneous j →
    ∀ (d : ℕ) (i : Fin (2 * d + 1)) (e : ℕ) (i' : Fin (2 * e + 1)),
      (j + e < d ∨ j + d < e ∨ Odd (j + d + e)) →
      ∫ ω, Yk ⟨d, i⟩ ω * peval P ω * Yk ⟨e, i'⟩ ω ∂sphMeasure = 0

/-- The Taylor projection leaf: both halves. -/
def taylorProjection_statement : Prop :=
  taylorProjection_product_statement ∧ taylorProjection_selection_statement

end ThermalCrystals.Ground
