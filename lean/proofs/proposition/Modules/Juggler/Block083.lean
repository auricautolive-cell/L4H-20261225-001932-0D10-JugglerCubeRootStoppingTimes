import Juggler.Descent

namespace Juggler.Block083

private theorem checked1 : oddBlock 11 679937 = true := by decide +kernel
private theorem checked2 : oddBlock 11 681985 = true := by decide +kernel
private theorem checked3 : oddBlock 11 684033 = true := by decide +kernel
private theorem checked4 : oddBlock 11 686081 = true := by decide +kernel

theorem covered (i : Nat) (lo : 679937 ≤ i) (hi : i < 688129) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 684033
  ·
    by_cases cut1_2 : i < 681985
    ·
      exact oddBlockSound 11 679937 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 681985 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 686081
    ·
      exact oddBlockSound 11 684033 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 686081 checked4 i (by omega) (by omega)

end Juggler.Block083
