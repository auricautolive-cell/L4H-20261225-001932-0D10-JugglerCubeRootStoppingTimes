import Juggler.Descent

namespace Juggler.Block051

private theorem checked1 : oddBlock 11 417793 = true := by decide +kernel
private theorem checked2 : oddBlock 11 419841 = true := by decide +kernel
private theorem checked3 : oddBlock 11 421889 = true := by decide +kernel
private theorem checked4 : oddBlock 11 423937 = true := by decide +kernel

theorem covered (i : Nat) (lo : 417793 ≤ i) (hi : i < 425985) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 421889
  ·
    by_cases cut1_2 : i < 419841
    ·
      exact oddBlockSound 11 417793 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 419841 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 423937
    ·
      exact oddBlockSound 11 421889 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 423937 checked4 i (by omega) (by omega)

end Juggler.Block051
