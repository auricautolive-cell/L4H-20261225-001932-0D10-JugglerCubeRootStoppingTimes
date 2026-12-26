import Juggler.Descent

namespace Juggler.Block208

private theorem checked1 : oddBlock 11 1703937 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1705985 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1708033 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1710081 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1703937 ≤ i) (hi : i < 1712129) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1708033
  ·
    by_cases cut1_2 : i < 1705985
    ·
      exact oddBlockSound 11 1703937 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1705985 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1710081
    ·
      exact oddBlockSound 11 1708033 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1710081 checked4 i (by omega) (by omega)

end Juggler.Block208
