import Juggler.Descent

namespace Juggler.Block093

private theorem checked1 : oddBlock 11 761857 = true := by decide +kernel
private theorem checked2 : oddBlock 11 763905 = true := by decide +kernel
private theorem checked3 : oddBlock 11 765953 = true := by decide +kernel
private theorem checked4 : oddBlock 11 768001 = true := by decide +kernel

theorem covered (i : Nat) (lo : 761857 ≤ i) (hi : i < 770049) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 765953
  ·
    by_cases cut1_2 : i < 763905
    ·
      exact oddBlockSound 11 761857 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 763905 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 768001
    ·
      exact oddBlockSound 11 765953 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 768001 checked4 i (by omega) (by omega)

end Juggler.Block093
