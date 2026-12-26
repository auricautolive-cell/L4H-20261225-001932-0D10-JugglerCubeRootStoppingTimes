import Juggler.Descent

namespace Juggler.Block197

private theorem checked1 : oddBlock 11 1613825 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1615873 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1617921 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1619969 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1613825 ≤ i) (hi : i < 1622017) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1617921
  ·
    by_cases cut1_2 : i < 1615873
    ·
      exact oddBlockSound 11 1613825 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1615873 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1619969
    ·
      exact oddBlockSound 11 1617921 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1619969 checked4 i (by omega) (by omega)

end Juggler.Block197
