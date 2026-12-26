import Juggler.Descent

namespace Juggler.Block202

private theorem checked1 : oddBlock 11 1654785 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1656833 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1658881 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1660929 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1654785 ≤ i) (hi : i < 1662977) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1658881
  ·
    by_cases cut1_2 : i < 1656833
    ·
      exact oddBlockSound 11 1654785 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1656833 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1660929
    ·
      exact oddBlockSound 11 1658881 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1660929 checked4 i (by omega) (by omega)

end Juggler.Block202
