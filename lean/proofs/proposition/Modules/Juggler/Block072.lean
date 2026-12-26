import Juggler.Descent

namespace Juggler.Block072

private theorem checked1 : oddBlock 11 589825 = true := by decide +kernel
private theorem checked2 : oddBlock 11 591873 = true := by decide +kernel
private theorem checked3 : oddBlock 11 593921 = true := by decide +kernel
private theorem checked4 : oddBlock 11 595969 = true := by decide +kernel

theorem covered (i : Nat) (lo : 589825 ≤ i) (hi : i < 598017) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 593921
  ·
    by_cases cut1_2 : i < 591873
    ·
      exact oddBlockSound 11 589825 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 591873 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 595969
    ·
      exact oddBlockSound 11 593921 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 595969 checked4 i (by omega) (by omega)

end Juggler.Block072
