import Juggler.Descent

namespace Juggler.Block150

private theorem checked1 : oddBlock 11 1228801 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1230849 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1232897 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1234945 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1228801 ≤ i) (hi : i < 1236993) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1232897
  ·
    by_cases cut1_2 : i < 1230849
    ·
      exact oddBlockSound 11 1228801 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1230849 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1234945
    ·
      exact oddBlockSound 11 1232897 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1234945 checked4 i (by omega) (by omega)

end Juggler.Block150
