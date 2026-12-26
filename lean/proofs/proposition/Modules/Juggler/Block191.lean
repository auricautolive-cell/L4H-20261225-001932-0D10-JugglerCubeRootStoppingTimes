import Juggler.Descent

namespace Juggler.Block191

private theorem checked1 : oddBlock 11 1564673 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1566721 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1568769 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1570817 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1564673 ≤ i) (hi : i < 1572865) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1568769
  ·
    by_cases cut1_2 : i < 1566721
    ·
      exact oddBlockSound 11 1564673 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1566721 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1570817
    ·
      exact oddBlockSound 11 1568769 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1570817 checked4 i (by omega) (by omega)

end Juggler.Block191
