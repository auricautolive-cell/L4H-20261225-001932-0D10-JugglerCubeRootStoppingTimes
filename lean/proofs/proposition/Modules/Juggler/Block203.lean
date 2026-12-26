import Juggler.Descent

namespace Juggler.Block203

private theorem checked1 : oddBlock 11 1662977 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1665025 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1667073 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1669121 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1662977 ≤ i) (hi : i < 1671169) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1667073
  ·
    by_cases cut1_2 : i < 1665025
    ·
      exact oddBlockSound 11 1662977 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1665025 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1669121
    ·
      exact oddBlockSound 11 1667073 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1669121 checked4 i (by omega) (by omega)

end Juggler.Block203
