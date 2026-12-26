/-
  II.5 の段 1・2a：Bochner の多項式の短い形と、1 段目の解の短い形。

  p = λ₀ − λ₁、q = λ₀ − λ₂、r = λ₁ − λ₂ とおく。
  * `Bj_quad`：95 項の Bj は交差項のない二次形式
      B = 2p²q²(2p² − pq + 2q²)α² + 2p²r²(2p² + pr + 2r²)β² + 2q²r²(2q² − qr + 2r²)γ² + 6p²q²r²η² + S(λ)、
      S(λ) = λ₀(λ₀ − λ₁)(λ₀ − λ₂) + λ₁(λ₁ − λ₀)(λ₁ − λ₂) + λ₂(λ₂ − λ₀)(λ₂ − λ₁)（Schur の式）。
  * `Pt`：点のデータ（λ、α, β, γ, η、f = e₂(α, β, γ, η) と逆数）。`X P k v`：e_k v の 1 段目の解（v = λ₀, λ₁, λ₂, α, β, γ, η）。
  * `DX P d e k v`：X P k v の、方向 (d, e) の微分。`GB`・`dGB`：B の勾配と、その方向微分。
  * `Rw P E k m`：e_k(e_m B) を (λ, α, β, γ, η, f, E) で書いた式。E k j = e_k f_j。
-/
import CFT.Cartan.SecondStageCompatibility
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {A : Type*} [CommRing A]

/-- Schur の式 -/
def schur (x y z : A) : A := x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y)

/-- 種類：定理。Bochner の多項式の短い形 -/
theorem Bj_quad [Algebra ℚ A] (l0 l1 l2 al be ga et : A) : Bj l0 l1 l2 al be ga et
    = 2 * (l0 - l1) ^ 2 * (l0 - l2) ^ 2 * (2 * (l0 - l1) ^ 2 - (l0 - l1) * (l0 - l2) + 2 * (l0 - l2) ^ 2) * al ^ 2
      + 2 * (l0 - l1) ^ 2 * (l1 - l2) ^ 2 * (2 * (l0 - l1) ^ 2 + (l0 - l1) * (l1 - l2) + 2 * (l1 - l2) ^ 2) * be ^ 2
      + 2 * (l0 - l2) ^ 2 * (l1 - l2) ^ 2 * (2 * (l0 - l2) ^ 2 - (l0 - l2) * (l1 - l2) + 2 * (l1 - l2) ^ 2) * ga ^ 2
      + 6 * (l0 - l1) ^ 2 * (l0 - l2) ^ 2 * (l1 - l2) ^ 2 * et ^ 2 + schur l0 l1 l2 := by
  unfold Bj schur
  ring

/-- 点のデータ（定義）。h = 1/2、ip = 1/p、iq = 1/q、ir = 1/r のつもり -/
structure Pt (A : Type*) where
  (h p q r ip iq ir l2 al be ga et f0 f1 f2 f3 : A)

/-- B の短い形（定義） -/
def BB (P : Pt A) : A := 2*P.p^2*P.q^2*(2*P.p^2-P.p*P.q+2*P.q^2)*P.al^2 + 2*P.p^2*P.r^2*(2*P.p^2+P.p*P.r+2*P.r^2)*P.be^2 + 2*P.q^2*P.r^2*(2*P.q^2-P.q*P.r+2*P.r^2)*P.ga^2 + 6*P.p^2*P.q^2*P.r^2*P.et^2 + (P.l2*(P.q^2-P.q*P.r+P.r^2) + (P.q+P.r)*(P.q-P.r)^2)

/-- 1 段目の解 e_k v（定義） -/
def X (P : Pt A) : Fin 3 → Fin 7 → A
  | 0, 0 => -(P.al*P.p*P.q*P.r)
  | 0, 1 => P.al*P.p*P.q^2
  | 0, 2 => -(P.al*P.p^2*P.q)
  | 0, 3 => ((3*P.q^2+P.r^2)*P.al^2 + (P.h*(P.l2+P.p) + P.r^2*(4*P.q^2-2*P.q*P.r+P.r^2)*P.ga^2 + 2*P.q^2*P.r*P.p*P.et^2 - P.r^2*P.f2)*P.ip^2 - P.r^2*P.be^2)
  | 0, 4 => ((3*P.q^2+2*P.r^2)*P.al*P.be + P.q^2*(P.q^2+3*P.r^2)*P.ga*P.et*P.ip^2 + P.q*P.f3*P.ip)
  | 0, 5 => (-(P.q*(2*P.q^2-3*P.q*P.r+3*P.r^2)*P.al*P.ga*P.ir) - P.q*P.p*P.be*P.et - P.p*P.f0*P.ir)
  | 0, 6 => (-(P.q*(4*P.q^2-6*P.q*P.r+3*P.r^2)*P.al*P.et*P.ir) - P.r*(5*P.q^2-4*P.q*P.r+2*P.r^2)*P.be*P.ga*P.iq + P.r*P.f1*P.iq)
  | 1, 0 => -(P.be*P.p*P.r^2)
  | 1, 1 => P.be*P.p*P.q*P.r
  | 1, 2 => -(P.be*P.p^2*P.r)
  | 1, 3 => ((2*P.q^2+3*P.r^2)*P.al*P.be + P.r^2*(3*P.q^2+P.r^2)*P.ga*P.et*P.ip^2 + P.r*P.f3*P.ip)
  | 1, 4 => (-(P.q^2*(6*P.q^2-6*P.q*P.r+5*P.r^2)*P.al^2*P.ir^2) - 3*P.p^2*P.be^2 - 3*P.q^4*P.ga^2*P.ip^2 - 2*P.q*(3*P.q^2-3*P.q*P.r+P.r^2)*P.et^2*P.ip + P.q^2*P.f2*P.ip^2 - P.h*((2*P.q^2-2*P.q*P.r+P.r^2)*P.l2 + 2*P.q^3-2*P.q^2*P.r-P.q*P.r^2+P.r^3)*P.ip^2*P.ir^2)
  | 1, 5 => (P.r*P.p*P.al*P.et - P.r*(3*P.q^2-3*P.q*P.r+2*P.r^2)*P.be*P.ga*P.iq - P.p*P.f1*P.iq)
  | 1, 6 => (-(P.q*(2*P.q^2-4*P.q*P.r+5*P.r^2)*P.al*P.ga*P.ir) - P.r*(3*P.q^2-6*P.q*P.r+4*P.r^2)*P.be*P.et*P.iq - P.q*P.f0*P.ir)
  | 2, 0 => P.ga*P.q*P.r^2
  | 2, 1 => -(P.ga*P.q^2*P.r)
  | 2, 2 => P.ga*P.p*P.q*P.r
  | 2, 3 => P.f0
  | 2, 4 => P.f1
  | 2, 5 => P.f2
  | 2, 6 => P.f3

/-- X P k v の方向 (d, e) の微分（定義）。d は (λ₀, λ₁, λ₂, α, β, γ, η) の変化、e は f の変化 -/
def DX (P : Pt A) (d : Fin 7 → A) (e : Fin 4 → A) : Fin 3 → Fin 7 → A
  | 0, 0 => (-P.al*P.q*P.r)*(d 0 - d 1) + (-P.al*P.p*P.r)*(d 0 - d 2) + (-P.al*P.p*P.q)*(d 1 - d 2) + (-P.p*P.q*P.r)*d 3
  | 0, 1 => (P.al*P.q^2)*(d 0 - d 1) + (2*P.al*P.p*P.q)*(d 0 - d 2) + (P.p*P.q^2)*d 3
  | 0, 2 => (-2*P.al*P.p*P.q)*(d 0 - d 1) + (-P.al*P.p^2)*(d 0 - d 2) + (-P.p^2*P.q)*d 3
  | 0, 3 => (-4*P.et^2*P.ip^3*P.p*P.q^2*P.r + 2*P.et^2*P.ip^2*P.q^2*P.r + 2*P.f2*P.ip^3*P.r^2 - 8*P.ga^2*P.ip^3*P.q^2*P.r^2 + 4*P.ga^2*P.ip^3*P.q*P.r^3 - 2*P.ga^2*P.ip^3*P.r^4 - 2*P.h*P.ip^3*P.l2 - 2*P.h*P.ip^3*P.p + P.h*P.ip^2)*(d 0 - d 1) + (6*P.al^2*P.q + 4*P.et^2*P.ip^2*P.p*P.q*P.r + 8*P.ga^2*P.ip^2*P.q*P.r^2 - 2*P.ga^2*P.ip^2*P.r^3)*(d 0 - d 2) + (2*P.al^2*P.r - 2*P.be^2*P.r + 2*P.et^2*P.ip^2*P.p*P.q^2 - 2*P.f2*P.ip^2*P.r + 8*P.ga^2*P.ip^2*P.q^2*P.r - 6*P.ga^2*P.ip^2*P.q*P.r^2 + 4*P.ga^2*P.ip^2*P.r^3)*(d 1 - d 2) + (P.h*P.ip^2)*d 2 + (2*P.al*(3*P.q^2 + P.r^2))*d 3 + (-2*P.be*P.r^2)*d 4 + (2*P.ga*P.ip^2*P.r^2*(4*P.q^2 - 2*P.q*P.r + P.r^2))*d 5 + (4*P.et*P.ip^2*P.p*P.q^2*P.r)*d 6 + (-P.ip^2*P.r^2)*e 2
  | 0, 4 => (-2*P.et*P.ga*P.ip^3*P.q^4 - 6*P.et*P.ga*P.ip^3*P.q^2*P.r^2 - P.f3*P.ip^2*P.q)*(d 0 - d 1) + (6*P.al*P.be*P.q + 4*P.et*P.ga*P.ip^2*P.q^3 + 6*P.et*P.ga*P.ip^2*P.q*P.r^2 + P.f3*P.ip)*(d 0 - d 2) + (4*P.al*P.be*P.r + 6*P.et*P.ga*P.ip^2*P.q^2*P.r)*(d 1 - d 2) + (P.be*(3*P.q^2 + 2*P.r^2))*d 3 + (P.al*(3*P.q^2 + 2*P.r^2))*d 4 + (P.et*P.ip^2*P.q^2*(P.q^2 + 3*P.r^2))*d 5 + (P.ga*P.ip^2*P.q^2*(P.q^2 + 3*P.r^2))*d 6 + (P.ip*P.q)*e 3
  | 0, 5 => (-P.be*P.et*P.q - P.f0*P.ir)*(d 0 - d 1) + (-6*P.al*P.ga*P.ir*P.q^2 + 6*P.al*P.ga*P.ir*P.q*P.r - 3*P.al*P.ga*P.ir*P.r^2 - P.be*P.et*P.p)*(d 0 - d 2) + (2*P.al*P.ga*P.ir^2*P.q^3 - 3*P.al*P.ga*P.ir^2*P.q^2*P.r + 3*P.al*P.ga*P.ir^2*P.q*P.r^2 + 3*P.al*P.ga*P.ir*P.q^2 - 6*P.al*P.ga*P.ir*P.q*P.r + P.f0*P.ir^2*P.p)*(d 1 - d 2) + (-P.ga*P.ir*P.q*(2*P.q^2 - 3*P.q*P.r + 3*P.r^2))*d 3 + (-P.et*P.p*P.q)*d 4 + (-P.al*P.ir*P.q*(2*P.q^2 - 3*P.q*P.r + 3*P.r^2))*d 5 + (-P.be*P.p*P.q)*d 6 + (-P.ir*P.p)*e 0
  | 0, 6 => (-12*P.al*P.et*P.ir*P.q^2 + 12*P.al*P.et*P.ir*P.q*P.r - 3*P.al*P.et*P.ir*P.r^2 + 5*P.be*P.ga*P.iq^2*P.q^2*P.r - 4*P.be*P.ga*P.iq^2*P.q*P.r^2 + 2*P.be*P.ga*P.iq^2*P.r^3 - 10*P.be*P.ga*P.iq*P.q*P.r + 4*P.be*P.ga*P.iq*P.r^2 - P.f1*P.iq^2*P.r)*(d 0 - d 2) + (4*P.al*P.et*P.ir^2*P.q^3 - 6*P.al*P.et*P.ir^2*P.q^2*P.r + 3*P.al*P.et*P.ir^2*P.q*P.r^2 + 6*P.al*P.et*P.ir*P.q^2 - 6*P.al*P.et*P.ir*P.q*P.r - 5*P.be*P.ga*P.iq*P.q^2 + 8*P.be*P.ga*P.iq*P.q*P.r - 6*P.be*P.ga*P.iq*P.r^2 + P.f1*P.iq)*(d 1 - d 2) + (-P.et*P.ir*P.q*(4*P.q^2 - 6*P.q*P.r + 3*P.r^2))*d 3 + (-P.ga*P.iq*P.r*(5*P.q^2 - 4*P.q*P.r + 2*P.r^2))*d 4 + (-P.be*P.iq*P.r*(5*P.q^2 - 4*P.q*P.r + 2*P.r^2))*d 5 + (-P.al*P.ir*P.q*(4*P.q^2 - 6*P.q*P.r + 3*P.r^2))*d 6 + (P.iq*P.r)*e 1
  | 1, 0 => (-P.be*P.r^2)*(d 0 - d 1) + (-2*P.be*P.p*P.r)*(d 1 - d 2) + (-P.p*P.r^2)*d 4
  | 1, 1 => (P.be*P.q*P.r)*(d 0 - d 1) + (P.be*P.p*P.r)*(d 0 - d 2) + (P.be*P.p*P.q)*(d 1 - d 2) + (P.p*P.q*P.r)*d 4
  | 1, 2 => (-2*P.be*P.p*P.r)*(d 0 - d 1) + (-P.be*P.p^2)*(d 1 - d 2) + (-P.p^2*P.r)*d 4
  | 1, 3 => (-6*P.et*P.ga*P.ip^3*P.q^2*P.r^2 - 2*P.et*P.ga*P.ip^3*P.r^4 - P.f3*P.ip^2*P.r)*(d 0 - d 1) + (4*P.al*P.be*P.q + 6*P.et*P.ga*P.ip^2*P.q*P.r^2)*(d 0 - d 2) + (6*P.al*P.be*P.r + 6*P.et*P.ga*P.ip^2*P.q^2*P.r + 4*P.et*P.ga*P.ip^2*P.r^3 + P.f3*P.ip)*(d 1 - d 2) + (P.be*(2*P.q^2 + 3*P.r^2))*d 3 + (P.al*(2*P.q^2 + 3*P.r^2))*d 4 + (P.et*P.ip^2*P.r^2*(3*P.q^2 + P.r^2))*d 5 + (P.ga*P.ip^2*P.r^2*(3*P.q^2 + P.r^2))*d 6 + (P.ip*P.r)*e 3
  | 1, 4 => (-6*P.be^2*P.p + 6*P.et^2*P.ip^2*P.q^3 - 6*P.et^2*P.ip^2*P.q^2*P.r + 2*P.et^2*P.ip^2*P.q*P.r^2 - 2*P.f2*P.ip^3*P.q^2 + 6*P.ga^2*P.ip^3*P.q^4 + 4*P.h*P.ip^3*P.ir^2*P.l2*P.q^2 - 4*P.h*P.ip^3*P.ir^2*P.l2*P.q*P.r + 2*P.h*P.ip^3*P.ir^2*P.l2*P.r^2 + 4*P.h*P.ip^3*P.ir^2*P.q^3 - 4*P.h*P.ip^3*P.ir^2*P.q^2*P.r - 2*P.h*P.ip^3*P.ir^2*P.q*P.r^2 + 2*P.h*P.ip^3*P.ir^2*P.r^3)*(d 0 - d 1) + (-24*P.al^2*P.ir^2*P.q^3 + 18*P.al^2*P.ir^2*P.q^2*P.r - 10*P.al^2*P.ir^2*P.q*P.r^2 - 18*P.et^2*P.ip*P.q^2 + 12*P.et^2*P.ip*P.q*P.r - 2*P.et^2*P.ip*P.r^2 + 2*P.f2*P.ip^2*P.q - 12*P.ga^2*P.ip^2*P.q^3 - 4*P.h*P.ip^2*P.ir^2*P.l2*P.q + 2*P.h*P.ip^2*P.ir^2*P.l2*P.r - 6*P.h*P.ip^2*P.ir^2*P.q^2 + 4*P.h*P.ip^2*P.ir^2*P.q*P.r + P.h*P.ip^2*P.ir^2*P.r^2)*(d 0 - d 2) + (12*P.al^2*P.ir^3*P.q^4 - 12*P.al^2*P.ir^3*P.q^3*P.r + 10*P.al^2*P.ir^3*P.q^2*P.r^2 + 6*P.al^2*P.ir^2*P.q^3 - 10*P.al^2*P.ir^2*P.q^2*P.r + 6*P.et^2*P.ip*P.q^2 - 4*P.et^2*P.ip*P.q*P.r + 4*P.h*P.ip^2*P.ir^3*P.l2*P.q^2 - 4*P.h*P.ip^2*P.ir^3*P.l2*P.q*P.r + 2*P.h*P.ip^2*P.ir^3*P.l2*P.r^2 + 4*P.h*P.ip^2*P.ir^3*P.q^3 - 4*P.h*P.ip^2*P.ir^3*P.q^2*P.r - 2*P.h*P.ip^2*P.ir^3*P.q*P.r^2 + 2*P.h*P.ip^2*P.ir^3*P.r^3 + 2*P.h*P.ip^2*P.ir^2*P.l2*P.q - 2*P.h*P.ip^2*P.ir^2*P.l2*P.r + 2*P.h*P.ip^2*P.ir^2*P.q^2 + 2*P.h*P.ip^2*P.ir^2*P.q*P.r - 3*P.h*P.ip^2*P.ir^2*P.r^2)*(d 1 - d 2) + (-P.h*P.ip^2*P.ir^2*(2*P.q^2 - 2*P.q*P.r + P.r^2))*d 2 + (-2*P.al*P.ir^2*P.q^2*(6*P.q^2 - 6*P.q*P.r + 5*P.r^2))*d 3 + (-6*P.be*P.p^2)*d 4 + (-6*P.ga*P.ip^2*P.q^4)*d 5 + (-4*P.et*P.ip*P.q*(3*P.q^2 - 3*P.q*P.r + P.r^2))*d 6 + (P.ip^2*P.q^2)*e 2
  | 1, 5 => (P.al*P.et*P.r - P.f1*P.iq)*(d 0 - d 1) + (3*P.be*P.ga*P.iq^2*P.q^2*P.r - 3*P.be*P.ga*P.iq^2*P.q*P.r^2 + 2*P.be*P.ga*P.iq^2*P.r^3 - 6*P.be*P.ga*P.iq*P.q*P.r + 3*P.be*P.ga*P.iq*P.r^2 + P.f1*P.iq^2*P.p)*(d 0 - d 2) + (P.al*P.et*P.p - 3*P.be*P.ga*P.iq*P.q^2 + 6*P.be*P.ga*P.iq*P.q*P.r - 6*P.be*P.ga*P.iq*P.r^2)*(d 1 - d 2) + (P.et*P.p*P.r)*d 3 + (-P.ga*P.iq*P.r*(3*P.q^2 - 3*P.q*P.r + 2*P.r^2))*d 4 + (-P.be*P.iq*P.r*(3*P.q^2 - 3*P.q*P.r + 2*P.r^2))*d 5 + (P.al*P.p*P.r)*d 6 + (-P.iq*P.p)*e 1
  | 1, 6 => (-6*P.al*P.ga*P.ir*P.q^2 + 8*P.al*P.ga*P.ir*P.q*P.r - 5*P.al*P.ga*P.ir*P.r^2 + 3*P.be*P.et*P.iq^2*P.q^2*P.r - 6*P.be*P.et*P.iq^2*P.q*P.r^2 + 4*P.be*P.et*P.iq^2*P.r^3 - 6*P.be*P.et*P.iq*P.q*P.r + 6*P.be*P.et*P.iq*P.r^2 - P.f0*P.ir)*(d 0 - d 2) + (2*P.al*P.ga*P.ir^2*P.q^3 - 4*P.al*P.ga*P.ir^2*P.q^2*P.r + 5*P.al*P.ga*P.ir^2*P.q*P.r^2 + 4*P.al*P.ga*P.ir*P.q^2 - 10*P.al*P.ga*P.ir*P.q*P.r - 3*P.be*P.et*P.iq*P.q^2 + 12*P.be*P.et*P.iq*P.q*P.r - 12*P.be*P.et*P.iq*P.r^2 + P.f0*P.ir^2*P.q)*(d 1 - d 2) + (-P.ga*P.ir*P.q*(2*P.q^2 - 4*P.q*P.r + 5*P.r^2))*d 3 + (-P.et*P.iq*P.r*(3*P.q^2 - 6*P.q*P.r + 4*P.r^2))*d 4 + (-P.al*P.ir*P.q*(2*P.q^2 - 4*P.q*P.r + 5*P.r^2))*d 5 + (-P.be*P.iq*P.r*(3*P.q^2 - 6*P.q*P.r + 4*P.r^2))*d 6 + (-P.ir*P.q)*e 0
  | 2, 0 => (P.ga*P.r^2)*(d 0 - d 2) + (2*P.ga*P.q*P.r)*(d 1 - d 2) + (P.q*P.r^2)*d 5
  | 2, 1 => (-2*P.ga*P.q*P.r)*(d 0 - d 2) + (-P.ga*P.q^2)*(d 1 - d 2) + (-P.q^2*P.r)*d 5
  | 2, 2 => (P.ga*P.q*P.r)*(d 0 - d 1) + (P.ga*P.p*P.r)*(d 0 - d 2) + (P.ga*P.p*P.q)*(d 1 - d 2) + (P.p*P.q*P.r)*d 5
  | 2, 3 => e 0
  | 2, 4 => e 1
  | 2, 5 => e 2
  | 2, 6 => e 3

/-- B の勾配（定義） -/
def GB (P : Pt A) : Fin 7 → A
  | 0 => 2*P.al^2*P.p*P.q*(P.p + P.q)*(4*P.p^2 + P.p*P.q + 4*P.q^2) + 2*P.be^2*P.p*P.r^2*(8*P.p^2 + 3*P.p*P.r + 4*P.r^2) + 12*P.et^2*P.p*P.q*P.r^2*(P.p + P.q) + 2*P.ga^2*P.q*P.r^2*(8*P.q^2 - 3*P.q*P.r + 4*P.r^2) + 2*P.l2*P.q - P.l2*P.r + 3*P.q^2 - 2*P.q*P.r - P.r^2
  | 1 => -2*P.al^2*P.p*P.q^2*(8*P.p^2 - 3*P.p*P.q + 4*P.q^2) + 2*P.be^2*P.p*P.r*(P.p - P.r)*(4*P.p^2 - P.p*P.r + 4*P.r^2) + 12*P.et^2*P.p*P.q^2*P.r*(P.p - P.r) + 2*P.ga^2*P.q^2*P.r*(4*P.q^2 - 3*P.q*P.r + 8*P.r^2) - P.l2*P.q + 2*P.l2*P.r - P.q^2 - 2*P.q*P.r + 3*P.r^2
  | 2 => -2*P.al^2*P.p^2*P.q*(4*P.p^2 - 3*P.p*P.q + 8*P.q^2) - 2*P.be^2*P.p^2*P.r*(4*P.p^2 + 3*P.p*P.r + 8*P.r^2) - 12*P.et^2*P.p^2*P.q*P.r*(P.q + P.r) - 2*P.ga^2*P.q*P.r*(P.q + P.r)*(4*P.q^2 + P.q*P.r + 4*P.r^2) - P.l2*P.q - P.l2*P.r - P.q^2 + 3*P.q*P.r - P.r^2
  | 3 => 4*P.al*P.p^2*P.q^2*(2*P.p^2 - P.p*P.q + 2*P.q^2)
  | 4 => 4*P.be*P.p^2*P.r^2*(2*P.p^2 + P.p*P.r + 2*P.r^2)
  | 5 => 4*P.ga*P.q^2*P.r^2*(2*P.q^2 - P.q*P.r + 2*P.r^2)
  | 6 => 12*P.et*P.p^2*P.q^2*P.r^2

/-- B の勾配の方向微分（定義） -/
def dGB (P : Pt A) (d : Fin 7 → A) : Fin 7 → A
  | 0 => (2*P.al^2*P.q*(16*P.p^3 + 15*P.p^2*P.q + 10*P.p*P.q^2 + 4*P.q^3) + 4*P.be^2*P.r^2*(12*P.p^2 + 3*P.p*P.r + 2*P.r^2) + 12*P.et^2*P.q*P.r^2*(2*P.p + P.q))*(d 0 - d 1) + (2*P.al^2*P.p*(4*P.p^3 + 10*P.p^2*P.q + 15*P.p*P.q^2 + 16*P.q^3) + 12*P.et^2*P.p*P.r^2*(P.p + 2*P.q) + 4*P.ga^2*P.r^2*(12*P.q^2 - 3*P.q*P.r + 2*P.r^2) + 2*(P.l2 + 3*P.q - P.r))*(d 0 - d 2) + (2*P.be^2*P.p*P.r*(16*P.p^2 + 9*P.p*P.r + 16*P.r^2) + 24*P.et^2*P.p*P.q*P.r*(P.p + P.q) + 2*P.ga^2*P.q*P.r*(16*P.q^2 - 9*P.q*P.r + 16*P.r^2) - P.l2 - 2*P.q - 2*P.r)*(d 1 - d 2) + (2*P.q - P.r)*d 2 + (4*P.al*P.p*P.q*(P.p + P.q)*(4*P.p^2 + P.p*P.q + 4*P.q^2))*d 3 + (4*P.be*P.p*P.r^2*(8*P.p^2 + 3*P.p*P.r + 4*P.r^2))*d 4 + (4*P.ga*P.q*P.r^2*(8*P.q^2 - 3*P.q*P.r + 4*P.r^2))*d 5 + (24*P.et*P.p*P.q*P.r^2*(P.p + P.q))*d 6
  | 1 => (-4*P.al^2*P.q^2*(12*P.p^2 - 3*P.p*P.q + 2*P.q^2) + 2*P.be^2*P.r*(16*P.p^3 - 15*P.p^2*P.r + 10*P.p*P.r^2 - 4*P.r^3) + 12*P.et^2*P.q^2*P.r*(2*P.p - P.r))*(d 0 - d 1) + (-2*P.al^2*P.p*P.q*(16*P.p^2 - 9*P.p*P.q + 16*P.q^2) + 24*P.et^2*P.p*P.q*P.r*(P.p - P.r) + 2*P.ga^2*P.q*P.r*(16*P.q^2 - 9*P.q*P.r + 16*P.r^2) - P.l2 - 2*P.q - 2*P.r)*(d 0 - d 2) + (2*P.be^2*P.p*(4*P.p^3 - 10*P.p^2*P.r + 15*P.p*P.r^2 - 16*P.r^3) + 12*P.et^2*P.p*P.q^2*(P.p - 2*P.r) + 4*P.ga^2*P.q^2*(2*P.q^2 - 3*P.q*P.r + 12*P.r^2) - 2*(-P.l2 + P.q - 3*P.r))*(d 1 - d 2) + (-P.q + 2*P.r)*d 2 + (-4*P.al*P.p*P.q^2*(8*P.p^2 - 3*P.p*P.q + 4*P.q^2))*d 3 + (4*P.be*P.p*P.r*(P.p - P.r)*(4*P.p^2 - P.p*P.r + 4*P.r^2))*d 4 + (4*P.ga*P.q^2*P.r*(4*P.q^2 - 3*P.q*P.r + 8*P.r^2))*d 5 + (24*P.et*P.p*P.q^2*P.r*(P.p - P.r))*d 6
  | 2 => (-2*P.al^2*P.p*P.q*(16*P.p^2 - 9*P.p*P.q + 16*P.q^2) - 2*P.be^2*P.p*P.r*(16*P.p^2 + 9*P.p*P.r + 16*P.r^2) - 24*P.et^2*P.p*P.q*P.r*(P.q + P.r))*(d 0 - d 1) + (-4*P.al^2*P.p^2*(2*P.p^2 - 3*P.p*P.q + 12*P.q^2) - 12*P.et^2*P.p^2*P.r*(2*P.q + P.r) - 2*P.ga^2*P.r*(16*P.q^3 + 15*P.q^2*P.r + 10*P.q*P.r^2 + 4*P.r^3) - P.l2 - 2*P.q + 3*P.r)*(d 0 - d 2) + (-4*P.be^2*P.p^2*(2*P.p^2 + 3*P.p*P.r + 12*P.r^2) - 12*P.et^2*P.p^2*P.q*(P.q + 2*P.r) - 2*P.ga^2*P.q*(4*P.q^3 + 10*P.q^2*P.r + 15*P.q*P.r^2 + 16*P.r^3) - P.l2 + 3*P.q - 2*P.r)*(d 1 - d 2) + (-P.q - P.r)*d 2 + (-4*P.al*P.p^2*P.q*(4*P.p^2 - 3*P.p*P.q + 8*P.q^2))*d 3 + (-4*P.be*P.p^2*P.r*(4*P.p^2 + 3*P.p*P.r + 8*P.r^2))*d 4 + (-4*P.ga*P.q*P.r*(P.q + P.r)*(4*P.q^2 + P.q*P.r + 4*P.r^2))*d 5 + (-24*P.et*P.p^2*P.q*P.r*(P.q + P.r))*d 6
  | 3 => (4*P.al*P.p*P.q^2*(8*P.p^2 - 3*P.p*P.q + 4*P.q^2))*(d 0 - d 1) + (4*P.al*P.p^2*P.q*(4*P.p^2 - 3*P.p*P.q + 8*P.q^2))*(d 0 - d 2) + (4*P.p^2*P.q^2*(2*P.p^2 - P.p*P.q + 2*P.q^2))*d 3
  | 4 => (4*P.be*P.p*P.r^2*(8*P.p^2 + 3*P.p*P.r + 4*P.r^2))*(d 0 - d 1) + (4*P.be*P.p^2*P.r*(4*P.p^2 + 3*P.p*P.r + 8*P.r^2))*(d 1 - d 2) + (4*P.p^2*P.r^2*(2*P.p^2 + P.p*P.r + 2*P.r^2))*d 4
  | 5 => (4*P.ga*P.q*P.r^2*(8*P.q^2 - 3*P.q*P.r + 4*P.r^2))*(d 0 - d 2) + (4*P.ga*P.q^2*P.r*(4*P.q^2 - 3*P.q*P.r + 8*P.r^2))*(d 1 - d 2) + (4*P.q^2*P.r^2*(2*P.q^2 - P.q*P.r + 2*P.r^2))*d 5
  | 6 => (24*P.et*P.p*P.q^2*P.r^2)*(d 0 - d 1) + (24*P.et*P.p^2*P.q*P.r^2)*(d 0 - d 2) + (24*P.et*P.p^2*P.q^2*P.r)*(d 1 - d 2) + (12*P.p^2*P.q^2*P.r^2)*d 6

/-- e_k B（定義） -/
def Lw (P : Pt A) (k : Fin 3) : A := ∑ v, GB P v * X P k v

/-- e_k(e_m B)（定義） -/
def Rw (P : Pt A) (E : Fin 3 → Fin 4 → A) (k m : Fin 3) : A :=
  ∑ v, (dGB P (X P k) v * X P m v + GB P v * DX P (X P k) (E k) m v)

/-- B の Hesse 行列は対称。仮定 hr は数学的には不要（点のデータではいつも成り立つので、付けたままにしている） -/
theorem hess_symm (P : Pt A) (hr : P.p = P.q - P.r) (u w : Fin 7 → A) : ∑ v, dGB P u v * w v = ∑ v, dGB P w v * u v := by
  simp only [Fin.sum_univ_seven, dGB]
  rw [hr]
  ring

end CFT.Cartan.Jet
