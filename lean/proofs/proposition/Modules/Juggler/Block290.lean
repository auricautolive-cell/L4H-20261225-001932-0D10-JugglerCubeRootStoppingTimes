import Juggler.Descent

namespace Juggler.Block290

private theorem checked1 : oddBlock 11 2375681 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2377729 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2379777 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2381825 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2375681 ≤ i) (hi : i < 2383873) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2379777
  ·
    by_cases cut1_2 : i < 2377729
    ·
      exact oddBlockSound 11 2375681 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2377729 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2381825
    ·
      exact oddBlockSound 11 2379777 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2381825 checked4 i (by omega) (by omega)

end Juggler.Block290
