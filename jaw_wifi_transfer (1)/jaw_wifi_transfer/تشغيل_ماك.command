#!/bin/bash
cd "$(dirname "$0")"
echo "جاري تشغيل ناقل الصور اللاسلكي..."
if command -v python3 >/dev/null 2>&1; then
  python3 naqel_server.py
else
  echo "لم يتم العثور على python3. يرجى تثبيته من python.org"
  read -p "اضغط Enter للإغلاق..."
fi
