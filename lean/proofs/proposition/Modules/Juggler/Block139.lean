import Juggler.Descent

namespace Juggler.Block139

private theorem checked1 : oddBlock 11 1138689 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1140737 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1142785 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1144833 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1138689 ≤ i) (hi : i < 1146881) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1142785
  ·
    by_cases cut1_2 : i < 1140737
    ·
      exact oddBlockSound 11 1138689 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1140737 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1144833
    ·
      exact oddBlockSound 11 1142785 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1144833 checked4 i (by omega) (by omega)

end Juggler.Block139
