import Juggler.Descent

namespace Juggler.Block087

private theorem checked1 : oddBlock 11 712705 = true := by decide +kernel
private theorem checked2 : oddBlock 11 714753 = true := by decide +kernel
private theorem checked3 : oddBlock 11 716801 = true := by decide +kernel
private theorem checked4 : oddBlock 11 718849 = true := by decide +kernel

theorem covered (i : Nat) (lo : 712705 ≤ i) (hi : i < 720897) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 716801
  ·
    by_cases cut1_2 : i < 714753
    ·
      exact oddBlockSound 11 712705 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 714753 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 718849
    ·
      exact oddBlockSound 11 716801 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 718849 checked4 i (by omega) (by omega)

end Juggler.Block087
