import Juggler.Descent

namespace Juggler.Block462

private theorem checked1 : oddBlock 11 3784705 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3786753 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3788801 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3790849 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3784705 ≤ i) (hi : i < 3792897) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3788801
  ·
    by_cases cut1_2 : i < 3786753
    ·
      exact oddBlockSound 11 3784705 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3786753 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3790849
    ·
      exact oddBlockSound 11 3788801 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3790849 checked4 i (by omega) (by omega)

end Juggler.Block462
