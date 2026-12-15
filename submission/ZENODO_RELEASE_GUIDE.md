# Инструкция по публикации (GitHub + Zenodo DOI + ECCC + IACR ePrint)

Локальный пакет полностью собран и проверен. Никаких внешних публикаций и пушей ещё не делалось. Ниже пошаговый порядок действий после того, как ты просмотришь PDF (`paper/main.pdf`) и проверишь имя, почту и аффилиацию.

## 1. Выложить чистый репозиторий на GitHub

`gh` уже залогинен под аккаунтом `ArseniyVarlamov`. Из корня репозитория `/Users/arceniy/workspaces/trace-monomial-multiplicative-complexity`:

```bash
gh repo create ArseniyVarlamov/trace-monomial-multiplicative-complexity \
  --public \
  --description "Multiplicative complexity lower bounds for single trace monomials via right-ideal Ore iteration (paper + Lean 4 formalization)" \
  --source=. \
  --remote=origin \
  --push
```

После пуша на вкладке Actions автоматически запустится workflow `Verify Lean 4 Formalization` (скачает кэш Mathlib, соберёт `TraceMonomialMC` и проверит `#print axioms`).

## 2. Привязать Zenodo и получить официальный DOI

1. Зайди на https://zenodo.org и войди через GitHub.
2. Перейди в Settings -> GitHub (https://zenodo.org/account/settings/github/) и включи переключатель напротив репозитория `ArseniyVarlamov/trace-monomial-multiplicative-complexity`.
3. Создай релиз `v1.0.0` на GitHub и прикрепи к нему `paper/main.pdf`:

```bash
gh release create v1.0.0 paper/main.pdf \
  --title "v1.0.0: Preprint and Lean 4 formalization" \
  --notes "Initial public release with compiled preprint (paper/main.pdf) and complete Lean 4.33.1 formalization (0 sorry, standard axioms only)."
```

4. Через 1-3 минуты Zenodo автоматически заархивирует релиз и выдаст постоянный DOI (`10.5281/zenodo.XXXXXXX`), метаданные подтянутся из `CITATION.cff`.

## 3. Подать на ECCC (основная площадка по теории сложности)

1. Зарегистрируйся или войди на https://eccc.weizmann.ac.il/.
2. Нажми Submit Paper.
3. Скопируй заголовок, ключевые слова и аннотацию из `submission/ECCC_SUBMISSION.md` и загрузи `paper/main.pdf`.
4. В комментарии можно указать ссылку на GitHub и Zenodo DOI (endorsement не требуется).

## 4. Подать на IACR Cryptology ePrint (опционально, параллельно)

1. Войди на https://eprint.iacr.org/submit.
2. Выбери категорию Foundations, скопируй метаданные из `submission/IACR_EPRINT_SUBMISSION.md` и загрузи `paper/main.pdf`.
3. Модерация обычно занимает 1-2 рабочих дня, endorsement не требуется.

## 5. Опционально: arXiv endorsement позже

Когда на руках уже есть Zenodo DOI, ECCC report number и зелёный GitHub Actions CI, достаточно короткого письма авторам `arXiv:2612.22834` или сообщения в Lean Zulip для endorsement в `cs.CC` / `cs.LO`.
