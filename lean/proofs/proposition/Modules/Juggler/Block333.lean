import Juggler.Descent

namespace Juggler.Block333

private theorem checked1 : oddBlock 11 2727937 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2729985 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2732033 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2734081 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2727937 ≤ i) (hi : i < 2736129) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2732033
  ·
    by_cases cut1_2 : i < 2729985
    ·
      exact oddBlockSound 11 2727937 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2729985 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2734081
    ·
      exact oddBlockSound 11 2732033 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2734081 checked4 i (by omega) (by omega)

end Juggler.Block333
