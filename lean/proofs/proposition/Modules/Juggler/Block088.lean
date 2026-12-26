import Juggler.Descent

namespace Juggler.Block088

private theorem checked1 : oddBlock 11 720897 = true := by decide +kernel
private theorem checked2 : oddBlock 11 722945 = true := by decide +kernel
private theorem checked3 : oddBlock 11 724993 = true := by decide +kernel
private theorem checked4 : oddBlock 11 727041 = true := by decide +kernel

theorem covered (i : Nat) (lo : 720897 ≤ i) (hi : i < 729089) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 724993
  ·
    by_cases cut1_2 : i < 722945
    ·
      exact oddBlockSound 11 720897 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 722945 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 727041
    ·
      exact oddBlockSound 11 724993 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 727041 checked4 i (by omega) (by omega)

end Juggler.Block088
