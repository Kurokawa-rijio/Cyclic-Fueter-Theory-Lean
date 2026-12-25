/-
  鍵 K3（XV.9 の線形化）：`FrameEinsteinLinear` の表を引くための simp 集合の宣言。数学の内容はない。
-/
import Mathlib.Tactic.Attr.Register
import Mathlib.Tactic.Ring

/-- `FrameEinsteinLinear` の表（構造定数、計量、接続、曲率の成分の値） -/
register_simp_attr frame_ein
